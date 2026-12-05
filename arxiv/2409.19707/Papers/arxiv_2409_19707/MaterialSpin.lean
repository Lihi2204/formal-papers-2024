module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrizio Neff, Sebastian Holthause, Sergey
   N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin, "A natural requirement for objective
   corotational rates -- on structure preserving corotational rates", arXiv:2409.19707 (v1),
   https://arxiv.org/abs/2409.19707. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19707.CorotationalCalculus
public import Papers.arxiv_2409_19707.SpinObjectivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Material Spins, Three-Term Representation, and Induced Stiffness Symmetry

Three-term isotropic representation theorem for Xiao–Bruhns–Meyers material relative spins
(Section 2.1, Definition 2.3, `\eqref{eqsecondhalf}`), explicit representations and minor
symmetry of the induced fourth-order stiffness operator `𝔸°(B)` (`\eqref{eqAAb}`, `\eqref{eqA230}`,
`\eqref{eqrepresA}`, `\eqref{eqminorsymA}`), isotropic stress-rate chain-rule stiffness formula
(`\eqref{eqapp227}`), and major symmetry of `𝔸°(B)` (Proposition 2.4) for `arXiv:2409.19707v1`,
formalized under standard Lean axioms.

## Main declarations

- `IsMaterialRelativeSpin`, `materialRelativeSpin3`,
  `isMaterialRelativeSpin_iff_exists_isotropic_weights`: material relative spin predicate,
  three-term spin `ν₁ sk(B D) + ν₂ sk(B² D) + ν₃ sk(B² D B)`, and iff representation theorem.
- `materialStiffnessOp`, `materialStiffnessMatOp`, `isMinorSymmetric_materialStiffnessMatOp`,
  `coe_materialStiffnessOp_eq_adCommutator`, `errata_eqAAb_nu3_disproof`: induced fourth-order
  stiffness operator `𝔸°(B)`, minor symmetry, commutator-bracket representation, and `\eqref{eqAAb}`
  erratum disproof.
- `corotationalRate_isotropic_leftCauchyGreen_eq_fderiv_materialStiffnessOp`,
  `fderiv_comp_log_materialStiffnessOp`: tangent stress stiffness chain rule `D°/Dt[σ(B)] =
  D_B σ(B)[𝔸°(B) D]`.
- `isMajorSymmetric_materialStiffnessOp`: major symmetry (Frobenius self-adjointness) of `𝔸°(B)`.

## Formalization Notes

In `pos_cor_1_2509.tex:1089` (`\eqref{eqAAb}`), the third term prints `B² sk(B D B) - sk(B² D B) B`
instead of `B sk(B² D B) - sk(B² D B) B` (used on line 1091). Since `B D B` is symmetric for
`B, D ∈ Sym3`, `sk(B D B) = 0`, so the line 1089 expression is non-symmetric and differs from
`𝔸°(B).D` (`errata_eqAAb_nu3_disproof`).
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace ContDiff

private lemma conj_mat3_mul (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X Y : Mat3) :
    ((Q : Mat3) * X * (Q : Mat3)ᵀ) * ((Q : Mat3) * Y * (Q : Mat3)ᵀ) =
      (Q : Mat3) * (X * Y) * (Q : Mat3)ᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Mat3)ᵀ (Q : Mat3) (Y * (Q : Mat3)ᵀ),
    mem_orthogonalGroup_fin3_iff'.mp Q.2, Matrix.one_mul]

private def sym3CoeCLM : Sym3 →L[ℝ] Mat3 where
  toFun X := (X : Mat3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_subtype_val

private lemma hasDerivAt_sym3_of_coe {f : ℝ → Sym3} {v : Sym3} {t : ℝ}
    (h : HasDerivAt (fun s ↦ (f s : Mat3)) (v : Mat3) t) : HasDerivAt f v t := by
  refine ((symPartCLM.hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · change f s = symPartCLM (f s : Mat3); rw [symPartCLM_apply, symPartSym3_coe]
  · change symPartCLM (v : Mat3) = v; rw [symPartCLM_apply, symPartSym3_coe]

private lemma hasDerivAt_coe_of_sym3 {f : ℝ → Sym3} {v : Sym3} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s : Mat3)) (v : Mat3) t :=
  ((sym3CoeCLM.hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl

/-! ### Section 2.1: Material Spins and Three-Term Representation Theorem -/

/-- Xiao–Bruhns–Meyers material relative spin predicate: `Υ̃(B, D)` is isotropic on `SymPosDef3`,
`ℝ`-linear in `D`, and degree-`0` homogeneous in `B` under positive dilations `B ↦ α • B`. -/
def IsMaterialRelativeSpin (Υtilde : Sym3 → Sym3 → Skew3) : Prop :=
  IsIsotropicRelativeSpin Υtilde ∧
    (∀ B ∈ SymPosDef3, ∃ L : Sym3 →ₗ[ℝ] Skew3, ∀ D : Sym3, Υtilde B D = L D) ∧
    (∀ B ∈ SymPosDef3, ∀ α : ℝ, 0 < α → ∀ D : Sym3, Υtilde (α • B) D = Υtilde B D)
theorem isMaterialRelativeSpin_def (Υtilde : Sym3 → Sym3 → Skew3) :
    IsMaterialRelativeSpin Υtilde = (IsIsotropicRelativeSpin Υtilde ∧
      (∀ B ∈ SymPosDef3, ∃ L : Sym3 →ₗ[ℝ] Skew3, ∀ D : Sym3, Υtilde B D = L D) ∧
      (∀ B ∈ SymPosDef3, ∀ α : ℝ, 0 < α → ∀ D : Sym3, Υtilde (α • B) D = Υtilde B D)) := by rfl
@[simp, grind =] theorem isMaterialRelativeSpin_iff (Υtilde : Sym3 → Sym3 → Skew3) :
    IsMaterialRelativeSpin Υtilde ↔ IsIsotropicRelativeSpin Υtilde ∧
      (∀ B ∈ SymPosDef3, ∃ L : Sym3 →ₗ[ℝ] Skew3, ∀ D : Sym3, Υtilde B D = L D) ∧
      (∀ B ∈ SymPosDef3, ∀ α : ℝ, 0 < α → ∀ D : Sym3, Υtilde (α • B) D = Υtilde B D) := by rfl

/-- Three-term material relative spin `ν₁ sk(B D) + ν₂ sk(B² D) + ν₃ sk(B² D B)` in `Skew3`. -/
noncomputable def materialRelativeSpin3 (ν₁ ν₂ ν₃ : ℝ) (B D : Sym3) : Skew3 :=
  skewPartSkew3 (ν₁ • ((B : Mat3) * (D : Mat3)) + ν₂ • ((B : Mat3) ^ 2 * (D : Mat3)) +
    ν₃ • ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3)))
theorem materialRelativeSpin3_def : materialRelativeSpin3 = fun (ν₁ ν₂ ν₃ : ℝ) (B D : Sym3) ↦
    skewPartSkew3 (ν₁ • ((B : Mat3) * (D : Mat3)) + ν₂ • ((B : Mat3) ^ 2 * (D : Mat3)) +
      ν₃ • ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3))) := by rfl
@[simp, grind =] theorem coe_materialRelativeSpin3 (ν₁ ν₂ ν₃ : ℝ) (B D : Sym3) :
    (materialRelativeSpin3 ν₁ ν₂ ν₃ B D : Mat3) =
      Matrix.infinitesimalRotation (ν₁ • ((B : Mat3) * (D : Mat3)) +
        ν₂ • ((B : Mat3) ^ 2 * (D : Mat3)) +
        ν₃ • ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3))) := by
  rw [materialRelativeSpin3_def, coe_skewPartSkew3]

private noncomputable def materialRelativeSpin3Lin (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    Sym3 →ₗ[ℝ] Skew3 where
  toFun D := materialRelativeSpin3 ν₁ ν₂ ν₃ B D
  map_add' D₁ D₂ := Subtype.ext <| by
    ext i j; simp only [AddSubgroup.coe_add, coe_materialRelativeSpin3,
      Matrix.infinitesimalRotation_apply, Matrix.mul_add, Matrix.add_mul, smul_add,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  map_smul' c D := Subtype.ext <| by
    have hcoeD : ((c • D : Sym3) : Mat3) = c • (D : Mat3) := rfl
    have hcoeS (S : Skew3) : ((c • S : Skew3) : Mat3) = c • (S : Mat3) := rfl
    rw [RingHom.id_apply, hcoeS]; ext i j
    simp only [coe_materialRelativeSpin3, hcoeD, Matrix.infinitesimalRotation_apply,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Additive three-summand decomposition of `materialRelativeSpin3`. -/
theorem coe_materialRelativeSpin3_eq_sum (ν₁ ν₂ ν₃ : ℝ) (B D : Sym3) :
    (materialRelativeSpin3 ν₁ ν₂ ν₃ B D : Mat3) =
      ν₁ • (skewPartSkew3 ((B : Mat3) * (D : Mat3)) : Mat3) +
        ν₂ • (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3)) : Mat3) +
        ν₃ • (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3)) : Mat3) := by
  ext i j
  simp only [coe_materialRelativeSpin3, coe_skewPartSkew3, Matrix.infinitesimalRotation_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Orthogonal equivariance of `materialRelativeSpin3` for fixed weights `ν₁, ν₂, ν₃`. -/
theorem coe_materialRelativeSpin3_conjSym3 (ν₁ ν₂ ν₃ : ℝ) (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (B D : Sym3) :
    (materialRelativeSpin3 ν₁ ν₂ ν₃ (conjSym3 (Q : Mat3) B) (conjSym3 (Q : Mat3) D) : Mat3) =
      (Q : Mat3) * (materialRelativeSpin3 ν₁ ν₂ ν₃ B D : Mat3) * (Q : Mat3)ᵀ := by
  have hBD : (conjSym3 (Q : Mat3) B : Mat3) * (conjSym3 (Q : Mat3) D : Mat3) =
      (Q : Mat3) * ((B : Mat3) * (D : Mat3)) * (Q : Mat3)ᵀ := by
    rw [coe_conjSym3, coe_conjSym3, conj_mat3_mul]
  have hB2 : (conjSym3 (Q : Mat3) B : Mat3) ^ 2 = (Q : Mat3) * (B : Mat3) ^ 2 * (Q : Mat3)ᵀ := by
    rw [sq, sq, coe_conjSym3, conj_mat3_mul]
  have hB2D : (conjSym3 (Q : Mat3) B : Mat3) ^ 2 * (conjSym3 (Q : Mat3) D : Mat3) =
      (Q : Mat3) * ((B : Mat3) ^ 2 * (D : Mat3)) * (Q : Mat3)ᵀ := by
    rw [hB2, coe_conjSym3, conj_mat3_mul]
  have hB2DB : (conjSym3 (Q : Mat3) B : Mat3) ^ 2 * (conjSym3 (Q : Mat3) D : Mat3) *
      (conjSym3 (Q : Mat3) B : Mat3) =
      (Q : Mat3) * ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3)) * (Q : Mat3)ᵀ := by
    rw [hB2D, coe_conjSym3, conj_mat3_mul]
  rw [coe_materialRelativeSpin3, coe_materialRelativeSpin3, hB2DB, hB2D, hBD]
  simp only [Matrix.infinitesimalRotation_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_assoc]

/-- Any three-term spin `materialRelativeSpin3 (ν₁ B) (ν₂ B) (ν₃ B) B D` with isotropic weights of
homogeneity degrees `-1, -2, -3` on `SymPosDef3` is a material relative spin. -/
theorem isMaterialRelativeSpin_materialRelativeSpin3 {ν₁ ν₂ ν₃ : Sym3 → ℝ}
    (hν₁ : IsIsotropicScalar ν₁) (hν₂ : IsIsotropicScalar ν₂) (hν₃ : IsIsotropicScalar ν₃)
    (hhom₁ : ∀ B ∈ SymPosDef3, ∀ α : ℝ, 0 < α → ν₁ (α • B) = α⁻¹ * ν₁ B)
    (hhom₂ : ∀ B ∈ SymPosDef3, ∀ α : ℝ, 0 < α → ν₂ (α • B) = (α ^ 2)⁻¹ * ν₂ B)
    (hhom₃ : ∀ B ∈ SymPosDef3, ∀ α : ℝ, 0 < α → ν₃ (α • B) = (α ^ 3)⁻¹ * ν₃ B) :
    IsMaterialRelativeSpin (fun B D ↦ materialRelativeSpin3 (ν₁ B) (ν₂ B) (ν₃ B) B D) := by
  refine ⟨(isIsotropicRelativeSpin_iff _).mpr fun Q B _ D ↦ ?_,
    fun B _ ↦ ⟨materialRelativeSpin3Lin (ν₁ B) (ν₂ B) (ν₃ B) B, fun _ ↦ rfl⟩,
    fun B hB α hα D ↦ Subtype.ext ?_⟩
  · rw [(isIsotropicScalar_iff _).mp hν₁ Q B, (isIsotropicScalar_iff _).mp hν₂ Q B,
      (isIsotropicScalar_iff _).mp hν₃ Q B, coe_materialRelativeSpin3_conjSym3]
  · dsimp only
    have hcoeB : ((α • B : Sym3) : Mat3) = α • (B : Mat3) := rfl
    rw [hhom₁ B hB α hα, hhom₂ B hB α hα, hhom₃ B hB α hα, coe_materialRelativeSpin3,
      coe_materialRelativeSpin3, hcoeB]
    congr 1; have hα0 : α ≠ 0 := hα.ne'; ext i j
    simp only [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; field_simp [hα0]

/-- Entrywise evaluation of `materialRelativeSpin3` at a diagonal matrix `diagSym3 μ`. -/
theorem coe_materialRelativeSpin3_diagSym3_apply (ν₁ ν₂ ν₃ : ℝ) (μ : Fin 3 → ℝ)
    (D : Sym3) (i j : Fin 3) :
    (materialRelativeSpin3 ν₁ ν₂ ν₃ (diagSym3 μ) D : Mat3) i j =
      (1 / 2 : ℝ) * (μ i - μ j) * (ν₁ + ν₂ * (μ i + μ j) + ν₃ * (μ i * μ j)) * (D : Mat3) i j := by
  have hDsym : (D : Mat3) j i = (D : Mat3) i j := (sym3_coe_isSymm D).apply i j
  have hB2 : (diagSym3 μ : Mat3) ^ 2 = Matrix.diagonal (fun k ↦ μ k ^ 2) := by
    rw [coe_diagSym3, Matrix.diagonal_pow]; rfl
  rw [coe_materialRelativeSpin3, hB2, coe_diagSym3, Matrix.infinitesimalRotation_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul, hDsym]; ring

private def diagSymBasis (k : Fin 3) : Sym3 :=
  ⟨Matrix.of fun u v ↦ if u = k ∧ v = k then 1 else 0, mem_selfAdjoint_mat3_iff.mpr <| by
    rw [Matrix.IsSymm]; ext u v; simp [Matrix.of_apply, and_comm]⟩

private def offDiagSymBasis (i j : Fin 3) : Sym3 :=
  ⟨Matrix.of fun u v ↦ if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then 1 else 0,
    mem_selfAdjoint_mat3_iff.mpr <| by
      rw [Matrix.IsSymm]; ext u v; simp [Matrix.of_apply, and_comm, or_comm]⟩

private def diagSignOrthogonal (s : Fin 3 → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1) :
    Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.diagonal s, by
    rw [mem_orthogonalGroup_fin3_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    rw [show (fun k ↦ s k * s k) = 1 from funext fun k ↦ by rcases hs k with hk | hk <;> simp [hk],
      Matrix.diagonal_one']⟩

private lemma exists_sign_sep_fin3 :
    ∀ i j p q : Fin 3, i ≠ j → p ≠ q → ¬((p = i ∧ q = j) ∨ (p = j ∧ q = i)) →
      ∃ r : Fin 3, (r = i ∨ r = j) ∧ r ≠ p ∧ r ≠ q := by decide

private lemma swap_offDiag_self :
    ∀ i j u v : Fin 3, ((Equiv.swap i j u = i ∧ Equiv.swap i j v = j) ∨
      (Equiv.swap i j u = j ∧ Equiv.swap i j v = i)) ↔
      ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) := by decide

private lemma swap_offDiag_other :
    ∀ i j k u v : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (((Equiv.swap i j u = i ∧ Equiv.swap i j v = k) ∨
        (Equiv.swap i j u = k ∧ Equiv.swap i j v = i)) ↔
        ((u = j ∧ v = k) ∨ (u = k ∧ v = j))) := by decide

private lemma materialRelativeSpin_diagSym3_structure
    {Υtilde : Sym3 → Sym3 → Skew3} (hmat : IsMaterialRelativeSpin Υtilde)
    {μ : Fin 3 → ℝ} (hμ : ∀ i, 0 < μ i) :
    let b := diagSym3 μ
    let g01 := (Υtilde b (offDiagSymBasis 0 1) : Mat3) 0 1
    let g02 := (Υtilde b (offDiagSymBasis 0 2) : Mat3) 0 2
    let g12 := (Υtilde b (offDiagSymBasis 1 2) : Mat3) 1 2
    (∀ D : Sym3,
      (Υtilde b D : Mat3) 0 1 = g01 * (D : Mat3) 0 1 ∧
      (Υtilde b D : Mat3) 0 2 = g02 * (D : Mat3) 0 2 ∧
      (Υtilde b D : Mat3) 1 2 = g12 * (D : Mat3) 1 2) ∧
    (μ 0 = μ 1 → g01 = 0 ∧ g12 = g02) ∧
    (μ 1 = μ 2 → g12 = 0 ∧ g02 = g01) := by
  intro b g01 g02 g12
  have hb : b ∈ SymPosDef3 := (diagSym3_mem_symPosDef3_iff μ).mpr hμ
  obtain ⟨hiso, hlin_all, _⟩ := hmat; obtain ⟨L, hL⟩ := hlin_all b hb
  have hsign_eq : ∀ (s : Fin 3 → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1) (D : Sym3) (p q : Fin 3),
      (Υtilde b (conjSym3 (Matrix.diagonal s) D) : Mat3) p q =
        s p * s q * (Υtilde b D : Mat3) p q := by
    intro s hs D p q; let Qs := diagSignOrthogonal s hs
    have hQb : conjSym3 (Qs : Mat3) b = b := Subtype.ext <| by
      dsimp only [Qs, diagSignOrthogonal, b]
      rw [coe_conjSym3, coe_diagSym3, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; ext k; rcases hs k with hk | hk <;> simp [hk]
    have heq := congrFun (congrFun ((isIsotropicRelativeSpin_iff _).mp hiso Qs b hb D) p) q
    rw [hQb] at heq; dsimp only [Qs, diagSignOrthogonal] at heq
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul] at heq; linarith
  have hdiag_zero : ∀ k : Fin 3, Υtilde b (diagSymBasis k) = 0 := fun k ↦ by
    apply Subtype.ext; ext p q; rw [AddSubgroup.coe_zero, Matrix.zero_apply]
    by_cases hpq : p = q
    · subst hpq
      have hsk := congrFun (congrFun (skew3_coe_transpose (Υtilde b (diagSymBasis k))) p) p
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk; linarith
    · let s : Fin 3 → ℝ := fun r ↦ if r = p then -1 else 1
      have hs : ∀ r, s r = 1 ∨ s r = -1 := fun r ↦ by by_cases hr : r = p <;> simp [s, hr]
      have hEk : conjSym3 (Matrix.diagonal s) (diagSymBasis k) = diagSymBasis k := Subtype.ext <| by
        ext u v; rw [coe_conjSym3, Matrix.diagonal_transpose, Matrix.mul_diagonal,
          Matrix.diagonal_mul]; dsimp only [diagSymBasis, Matrix.of_apply]
        by_cases huv : u = k ∧ v = k
        · rcases huv with ⟨huk, hvk⟩; rw [huk, hvk]; rcases hs k with hk | hk <;> simp [hk]
        · simp [huv]
      have hsq := hsign_eq s hs (diagSymBasis k) p q
      rw [hEk, show s p = -1 by simp [s], show s q = 1 by simp [s, Ne.symm hpq]] at hsq; linarith
  have hoff_other : ∀ {i j p q : Fin 3}, i ≠ j → p ≠ q → ¬((p = i ∧ q = j) ∨ (p = j ∧ q = i)) →
      (Υtilde b (offDiagSymBasis i j) : Mat3) p q = 0 := by
    intro i j p q hij hpq hnot
    rcases exists_sign_sep_fin3 i j p q hij hpq hnot with ⟨r, hrij, hrp, hrq⟩
    let s : Fin 3 → ℝ := fun x ↦ if x = r then -1 else 1
    have hs : ∀ x, s x = 1 ∨ s x = -1 := fun x ↦ by by_cases hx : x = r <;> simp [s, hx]
    have hsisj : s i * s j = -1 := by rcases hrij with rfl | rfl <;> simp [s, hij, Ne.symm hij]
    have hconjS : conjSym3 (Matrix.diagonal s) (offDiagSymBasis i j) =
        (s i * s j) • offDiagSymBasis i j := Subtype.ext <| by
      have hcoe : (((s i * s j) • offDiagSymBasis i j : Sym3) : Mat3) =
          (s i * s j) • (offDiagSymBasis i j : Mat3) := rfl
      rw [hcoe]; ext u v
      rw [coe_conjSym3, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.smul_apply, smul_eq_mul]; dsimp only [offDiagSymBasis, Matrix.of_apply]
      by_cases h1 : u = i ∧ v = j
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · by_cases h2 : u = j ∧ v = i
        · rcases h2 with ⟨rfl, rfl⟩; simp [mul_comm]
        · simp [h1, h2]
    have hsq := hsign_eq s hs (offDiagSymBasis i j) p q
    rw [hconjS, hL, map_smul, hsisj, show s p * s q = 1 by simp [s, Ne.symm hrp, Ne.symm hrq]]
      at hsq
    rw [show ((-1 : ℝ) • L (offDiagSymBasis i j) : Skew3) = -L (offDiagSymBasis i j) by simp,
      AddSubgroup.coe_neg, Matrix.neg_apply, ← hL] at hsq; linarith
  have hswap_deg : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → μ i = μ j →
      (Υtilde b (offDiagSymBasis i j) : Mat3) i j = 0 ∧
        (Υtilde b (offDiagSymBasis j k) : Mat3) j k =
          (Υtilde b (offDiagSymBasis i k) : Mat3) i k := by
    intro i j k hij hik hjk hmij; let P := permOrthogonal (Equiv.swap i j)
    have hPb : conjSym3 (P : Mat3) b = b := Subtype.ext <| by
      ext u v; rw [coe_conjSym3, permOrthogonal_conj_apply]; dsimp only [b]; rw [coe_diagSym3]
      by_cases huv : u = v
      · subst huv; simp only [Matrix.diagonal_apply_eq]
        by_cases hui : u = i
        · subst hui; simp [hmij]
        · by_cases huj : u = j
          · subst huj; simp [hmij]
          · simp [Equiv.swap_apply_of_ne_of_ne hui huj]
      · simp [Matrix.diagonal_apply_ne _ huv,
          Matrix.diagonal_apply_ne _ (fun h ↦ huv ((Equiv.swap i j).injective h))]
    have hPSij : conjSym3 (P : Mat3) (offDiagSymBasis i j) = offDiagSymBasis i j :=
      Subtype.ext <| by
        ext u v; rw [coe_conjSym3, permOrthogonal_conj_apply]
        dsimp only [offDiagSymBasis, Matrix.of_apply]; simp [swap_offDiag_self i j u v]
    have hPSik : conjSym3 (P : Mat3) (offDiagSymBasis i k) = offDiagSymBasis j k :=
      Subtype.ext <| by
        ext u v; rw [coe_conjSym3, permOrthogonal_conj_apply]
        dsimp only [offDiagSymBasis, Matrix.of_apply]
        simp [swap_offDiag_other i j k u v hij hik hjk]
    have heq1 := congrFun (congrFun
      ((isIsotropicRelativeSpin_iff _).mp hiso P b hb (offDiagSymBasis i j)) i) j
    rw [hPb, hPSij, permOrthogonal_conj_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at heq1
    have hsk := congrFun (congrFun (skew3_coe_transpose (Υtilde b (offDiagSymBasis i j))) i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk
    have heq2 := congrFun (congrFun
      ((isIsotropicRelativeSpin_iff _).mp hiso P b hb (offDiagSymBasis i k)) j) k
    rw [hPb, hPSik, permOrthogonal_conj_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm] at heq2
    exact ⟨by linarith, heq2⟩
  refine ⟨fun D ↦ ?_, fun h01 ↦ hswap_deg (by decide) (by decide) (by decide) h01, fun h12 ↦ ?_⟩
  · have hD_decomp : D = (D : Mat3) 0 0 • diagSymBasis 0 + (D : Mat3) 1 1 • diagSymBasis 1 +
        (D : Mat3) 2 2 • diagSymBasis 2 + (D : Mat3) 0 1 • offDiagSymBasis 0 1 +
        (D : Mat3) 0 2 • offDiagSymBasis 0 2 + (D : Mat3) 1 2 • offDiagSymBasis 1 2 :=
      Subtype.ext <| by
        have hsym := sym3_coe_isSymm D
        have hcoe_smul (c : ℝ) (X : Sym3) : ((c • X : Sym3) : Mat3) = c • (X : Mat3) := rfl
        ext u v; simp only [AddSubgroup.coe_add, hcoe_smul, diagSymBasis, offDiagSymBasis,
          Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        fin_cases u <;> fin_cases v <;> simp [hsym.apply 0 1, hsym.apply 0 2, hsym.apply 1 2]
    have hLD : Υtilde b D = (D : Mat3) 0 1 • Υtilde b (offDiagSymBasis 0 1) +
        (D : Mat3) 0 2 • Υtilde b (offDiagSymBasis 0 2) +
        (D : Mat3) 1 2 • Υtilde b (offDiagSymBasis 1 2) := by
      conv_lhs => rw [hD_decomp]
      simp only [hL, map_add, map_smul]
      simp only [← hL, hdiag_zero 0, hdiag_zero 1, hdiag_zero 2, smul_zero, add_zero, zero_add]
    have hcoe_smul (c : ℝ) (X : Skew3) : ((c • X : Skew3) : Mat3) = c • (X : Mat3) := rfl
    have h01_02 :=
      hoff_other (i := 0) (j := 2) (p := 0) (q := 1) (by decide) (by decide) (by decide)
    have h01_12 :=
      hoff_other (i := 1) (j := 2) (p := 0) (q := 1) (by decide) (by decide) (by decide)
    have h02_01 :=
      hoff_other (i := 0) (j := 1) (p := 0) (q := 2) (by decide) (by decide) (by decide)
    have h02_12 :=
      hoff_other (i := 1) (j := 2) (p := 0) (q := 2) (by decide) (by decide) (by decide)
    have h12_01 :=
      hoff_other (i := 0) (j := 1) (p := 1) (q := 2) (by decide) (by decide) (by decide)
    have h12_02 :=
      hoff_other (i := 0) (j := 2) (p := 1) (q := 2) (by decide) (by decide) (by decide)
    exact ⟨by rw [hLD]; simp [AddSubgroup.coe_add, hcoe_smul, h01_02, h01_12, g01, mul_comm],
      by rw [hLD]; simp [AddSubgroup.coe_add, hcoe_smul, h02_01, h02_12, g02, mul_comm],
      by rw [hLD]; simp [AddSubgroup.coe_add, hcoe_smul, h12_01, h12_02, g12, mul_comm]⟩
  · obtain ⟨hz, heq⟩ := hswap_deg (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) h12
    have hsym20 : offDiagSymBasis 2 0 = offDiagSymBasis 0 2 :=
      Subtype.ext (by ext u v; simp [offDiagSymBasis, or_comm])
    have hsym10 : offDiagSymBasis 1 0 = offDiagSymBasis 0 1 :=
      Subtype.ext (by ext u v; simp [offDiagSymBasis, or_comm])
    rw [hsym20, hsym10] at heq
    have hsk20 := congrFun (congrFun (skew3_coe_transpose (Υtilde b (offDiagSymBasis 0 2))) 0) 2
    have hsk10 := congrFun (congrFun (skew3_coe_transpose (Υtilde b (offDiagSymBasis 0 1))) 0) 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsk20 hsk10
    exact ⟨hz, by dsimp only [g02, g01]; linarith⟩

private noncomputable def solveVandermondeWeights (μ : Fin 3 → ℝ) (g01 g02 g12 : ℝ) :
    ℝ × ℝ × ℝ :=
  if μ 0 = μ 1 then
    if μ 1 = μ 2 then (0, 0, 0) else (2 * g02 / (μ 0 - μ 2), 0, 0)
  else if μ 1 = μ 2 then
    (2 * g01 / (μ 0 - μ 1), 0, 0)
  else
    let c01 := 2 * g01 / (μ 0 - μ 1); let c02 := 2 * g02 / (μ 0 - μ 2)
    let c12 := 2 * g12 / (μ 1 - μ 2)
    let ν₃ := ((c01 - c02) / (μ 1 - μ 2) - (c02 - c12) / (μ 0 - μ 1)) / (μ 0 - μ 2)
    let ν₂ := (c01 - c02) / (μ 1 - μ 2) - μ 0 * ν₃
    (c01 - ν₂ * (μ 0 + μ 1) - ν₃ * (μ 0 * μ 1), ν₂, ν₃)

private lemma solveVandermondeWeights_spec {μ : Fin 3 → ℝ} {g01 g02 g12 : ℝ}
    (hanti : Antitone μ) (hdeg01 : μ 0 = μ 1 → g01 = 0 ∧ g12 = g02)
    (hdeg12 : μ 1 = μ 2 → g12 = 0 ∧ g02 = g01) :
    let w := solveVandermondeWeights μ g01 g02 g12
    (1 / 2 : ℝ) * (μ 0 - μ 1) * (w.1 + w.2.1 * (μ 0 + μ 1) + w.2.2 * (μ 0 * μ 1)) = g01 ∧
    (1 / 2 : ℝ) * (μ 0 - μ 2) * (w.1 + w.2.1 * (μ 0 + μ 2) + w.2.2 * (μ 0 * μ 2)) = g02 ∧
    (1 / 2 : ℝ) * (μ 1 - μ 2) * (w.1 + w.2.1 * (μ 1 + μ 2) + w.2.2 * (μ 1 * μ 2)) = g12 := by
  dsimp only [solveVandermondeWeights]
  by_cases h01 : μ 0 = μ 1
  · obtain ⟨hg01, hg12_02⟩ := hdeg01 h01; rw [ite_eq_left_iff.mpr fun h ↦ absurd h01 h]
    by_cases h12 : μ 1 = μ 2
    · obtain ⟨hg12, _⟩ := hdeg12 h12; rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hne : μ 0 - μ 2 ≠ 0 := by rw [h01]; exact sub_ne_zero.mpr h12
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12]; dsimp only
      refine ⟨by rw [h01]; linarith, by field_simp [hne]; ring, ?_⟩
      rw [hg12_02, ← h01]; field_simp [hne]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01]
    by_cases h12 : μ 1 = μ 2
    · obtain ⟨hg12, hg02_01⟩ := hdeg12 h12; have hne : μ 0 - μ 1 ≠ 0 := sub_ne_zero.mpr h01
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h]; dsimp only
      refine ⟨by field_simp [hne]; ring, ?_, by rw [h12]; linarith⟩
      rw [← h12, hg02_01]; field_simp [hne]; ring
    · have h02 : μ 0 ≠ μ 2 := fun h ↦ h01 (by
        have := hanti (show (0 : Fin 3) ≤ 1 by decide)
        have := hanti (show (1 : Fin 3) ≤ 2 by decide); linarith)
      have hne01 := sub_ne_zero.mpr h01; have hne12 := sub_ne_zero.mpr h12
      have hne02 := sub_ne_zero.mpr h02
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12]; dsimp only
      refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hne01, hne12, hne02]; ring)

private lemma skew3_ext_upper {A B : Skew3}
    (h01 : (A : Mat3) 0 1 = (B : Mat3) 0 1) (h02 : (A : Mat3) 0 2 = (B : Mat3) 0 2)
    (h12 : (A : Mat3) 1 2 = (B : Mat3) 1 2) : A = B := by
  apply Subtype.ext
  have hentry (i j : Fin 3) : (A : Mat3) j i = -(A : Mat3) i j ∧
      (B : Mat3) j i = -(B : Mat3) i j :=
    ⟨by simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
          congrFun (congrFun (skew3_coe_transpose A) i) j,
     by simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
          congrFun (congrFun (skew3_coe_transpose B) i) j⟩
  ext p q; fin_cases p <;> fin_cases q
  · change (A : Mat3) 0 0 = (B : Mat3) 0 0; linarith [(hentry 0 0).1, (hentry 0 0).2]
  · exact h01
  · exact h02
  · change (A : Mat3) 1 0 = (B : Mat3) 1 0; linarith [(hentry 0 1).1, (hentry 0 1).2, h01]
  · change (A : Mat3) 1 1 = (B : Mat3) 1 1; linarith [(hentry 1 1).1, (hentry 1 1).2]
  · exact h12
  · change (A : Mat3) 2 0 = (B : Mat3) 2 0; linarith [(hentry 0 2).1, (hentry 0 2).2, h02]
  · change (A : Mat3) 2 1 = (B : Mat3) 2 1; linarith [(hentry 1 2).1, (hentry 1 2).2, h12]
  · change (A : Mat3) 2 2 = (B : Mat3) 2 2; linarith [(hentry 2 2).1, (hentry 2 2).2]

/-- **Three-Term Representation Theorem for Material Spins.** A relative spin
`Υ̃ : Sym3 → Sym3 → Skew3` satisfies `IsMaterialRelativeSpin Υ̃` if and only if there exist
isotropic scalar functions `ν₁, ν₂, ν₃ : Sym3 → ℝ` of homogeneity degrees `-1, -2, -3` on
`SymPosDef3` such that `Υ̃(B, D) = ν₁(B) sk(B D) + ν₂(B) sk(B² D) + ν₃(B) sk(B² D B)` for all
`B ∈ SymPosDef3` and `D : Sym3`. -/
theorem isMaterialRelativeSpin_iff_exists_isotropic_weights (Υtilde : Sym3 → Sym3 → Skew3) :
    IsMaterialRelativeSpin Υtilde ↔
      ∃ ν₁ ν₂ ν₃ : Sym3 → ℝ,
        IsIsotropicScalar ν₁ ∧ IsIsotropicScalar ν₂ ∧ IsIsotropicScalar ν₃ ∧
        (∀ B ∈ SymPosDef3, ∀ α : ℝ, 0 < α → ν₁ (α • B) = α⁻¹ * ν₁ B) ∧
        (∀ B ∈ SymPosDef3, ∀ α : ℝ, 0 < α → ν₂ (α • B) = (α ^ 2)⁻¹ * ν₂ B) ∧
        (∀ B ∈ SymPosDef3, ∀ α : ℝ, 0 < α → ν₃ (α • B) = (α ^ 3)⁻¹ * ν₃ B) ∧
        ∀ B ∈ SymPosDef3, ∀ D : Sym3,
          Υtilde B D = materialRelativeSpin3 (ν₁ B) (ν₂ B) (ν₃ B) B D := by
  refine ⟨fun hmat ↦ ?_, fun ⟨ν₁, ν₂, ν₃, h1, h2, h3, hh1, hh2, hh3, heq⟩ ↦ ?_⟩
  · let bOf : Sym3 → Sym3 := fun B ↦ diagSym3 (principalEigenvalues B)
    let g01Of : Sym3 → ℝ := fun B ↦ (Υtilde (bOf B) (offDiagSymBasis 0 1) : Mat3) 0 1
    let g02Of : Sym3 → ℝ := fun B ↦ (Υtilde (bOf B) (offDiagSymBasis 0 2) : Mat3) 0 2
    let g12Of : Sym3 → ℝ := fun B ↦ (Υtilde (bOf B) (offDiagSymBasis 1 2) : Mat3) 1 2
    let wOf : Sym3 → ℝ × ℝ × ℝ := fun B ↦
      solveVandermondeWeights (principalEigenvalues B) (g01Of B) (g02Of B) (g12Of B)
    have hw_iso : ∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3),
        wOf (conjSym3 (Q : Mat3) B) = wOf B := fun Q B ↦ by
      simp only [wOf, bOf, g01Of, g02Of, g12Of, principalEigenvalues_conjSym3 Q B]
    have hg_smul : ∀ B ∈ SymPosDef3, ∀ {α : ℝ}, 0 < α →
        g01Of (α • B) = g01Of B ∧ g02Of (α • B) = g02Of B ∧ g12Of (α • B) = g12Of B := by
      intro B hB α hα
      have hb_pos :=
        (diagSym3_mem_symPosDef3_iff _).mpr (principalEigenvalues_pos_of_mem_symPosDef3 hB)
      have hb_smul : bOf (α • B) = α • bOf B := Subtype.ext <| by
        have hcoe : ((α • bOf B : Sym3) : Mat3) = α • (bOf B : Mat3) := rfl
        rw [hcoe]; dsimp only [bOf]
        rw [coe_diagSym3, coe_diagSym3, principalEigenvalues_smul_of_nonneg B hα.le,
          Matrix.diagonal_smul]
      simp only [g01Of, g02Of, g12Of, hb_smul, hmat.2.2 (bOf B) hb_pos α hα, and_self]
    have hscale : ∀ (μ : Fin 3 → ℝ) (g01 g02 g12 : ℝ) {α : ℝ}, 0 < α →
        let w := solveVandermondeWeights μ g01 g02 g12
        let wα := solveVandermondeWeights (α • μ) g01 g02 g12
        wα.1 = α⁻¹ * w.1 ∧ wα.2.1 = (α ^ 2)⁻¹ * w.2.1 ∧ wα.2.2 = (α ^ 3)⁻¹ * w.2.2 := by
      intro μ g01 g02 g12 α hα; have hα0 : α ≠ 0 := hα.ne'
      dsimp only [solveVandermondeWeights, Pi.smul_apply, smul_eq_mul]
      by_cases h01 : μ 0 = μ 1
      · have h01' : α * μ 0 = α * μ 1 := by rw [h01]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h01' h, ite_eq_left_iff.mpr fun h ↦ absurd h01 h]
        by_cases h12 : μ 1 = μ 2
        · have h12' : α * μ 1 = α * μ 2 := by rw [h12]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h12' h, ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
          simp
        · have h12' : α * μ 1 ≠ α * μ 2 := fun h ↦ h12 (mul_left_cancel₀ hα0 h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12', ite_eq_right_iff.mpr fun h ↦ absurd h h12]
          refine ⟨by field_simp [hα0], by simp, by simp⟩
      · have h01' : α * μ 0 ≠ α * μ 1 := fun h ↦ h01 (mul_left_cancel₀ hα0 h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01', ite_eq_right_iff.mpr fun h ↦ absurd h h01]
        by_cases h12 : μ 1 = μ 2
        · have h12' : α * μ 1 = α * μ 2 := by rw [h12]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h12' h, ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
          refine ⟨by field_simp [hα0], by simp, by simp⟩
        · have h12' : α * μ 1 ≠ α * μ 2 := fun h ↦ h12 (mul_left_cancel₀ hα0 h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12', ite_eq_right_iff.mpr fun h ↦ absurd h h12]
          refine ⟨?_, ?_, ?_⟩ <;> field_simp [hα0]
    refine ⟨fun B ↦ (wOf B).1, fun B ↦ (wOf B).2.1, fun B ↦ (wOf B).2.2,
      (isIsotropicScalar_iff _).mpr fun Q B ↦ congrArg Prod.fst (hw_iso Q B),
      (isIsotropicScalar_iff _).mpr fun Q B ↦ congrArg (fun p ↦ p.2.1) (hw_iso Q B),
      (isIsotropicScalar_iff _).mpr fun Q B ↦ congrArg (fun p ↦ p.2.2) (hw_iso Q B),
      fun B hB α hα ↦ ?_, fun B hB α hα ↦ ?_, fun B hB α hα ↦ ?_, fun B hB D ↦ ?_⟩
    · obtain ⟨hg1, hg2, hg3⟩ := hg_smul B hB hα
      simpa only [wOf, principalEigenvalues_smul_of_nonneg B hα.le, hg1, hg2, hg3] using
        (hscale (principalEigenvalues B) (g01Of B) (g02Of B) (g12Of B) hα).1
    · obtain ⟨hg1, hg2, hg3⟩ := hg_smul B hB hα
      simpa only [wOf, principalEigenvalues_smul_of_nonneg B hα.le, hg1, hg2, hg3] using
        (hscale (principalEigenvalues B) (g01Of B) (g02Of B) (g12Of B) hα).2.1
    · obtain ⟨hg1, hg2, hg3⟩ := hg_smul B hB hα
      simpa only [wOf, principalEigenvalues_smul_of_nonneg B hα.le, hg1, hg2, hg3] using
        (hscale (principalEigenvalues B) (g01Of B) (g02Of B) (g12Of B) hα).2.2
    · obtain ⟨U, hBU⟩ := exists_orthogonal_conj_principalEigenvalues B
      have hμ_pos := principalEigenvalues_pos_of_mem_symPosDef3 hB
      have hb_pos := (diagSym3_mem_symPosDef3_iff (principalEigenvalues B)).mpr hμ_pos
      obtain ⟨hD_entries, hdeg01, hdeg12⟩ := materialRelativeSpin_diagSym3_structure hmat hμ_pos
      obtain ⟨hv01, hv02, hv12⟩ :=
        solveVandermondeWeights_spec (antitone_principalEigenvalues B) hdeg01 hdeg12
      have hb_eq : ∀ Dbar : Sym3,
          Υtilde (bOf B) Dbar =
            materialRelativeSpin3 (wOf B).1 (wOf B).2.1 (wOf B).2.2 (bOf B) Dbar := fun Dbar ↦ by
        obtain ⟨he01, he02, he12⟩ := hD_entries Dbar
        exact skew3_ext_upper
          (by rw [he01, coe_materialRelativeSpin3_diagSym3_apply, hv01])
          (by rw [he02, coe_materialRelativeSpin3_diagSym3_apply, hv02])
          (by rw [he12, coe_materialRelativeSpin3_diagSym3_apply, hv12])
      set Dbar := conjSym3 (U : Mat3)ᵀ D
      have hD_restore : conjSym3 (U : Mat3) Dbar = D := Subtype.ext <| by
        have hUUT := mem_orthogonalGroup_fin3_iff.mp U.2
        dsimp only [Dbar]; rw [coe_conjSym3, coe_conjSym3, Matrix.transpose_transpose]
        calc (U : Mat3) * ((U : Mat3)ᵀ * (D : Mat3) * (U : Mat3)) * (U : Mat3)ᵀ
            = ((U : Mat3) * (U : Mat3)ᵀ) * (D : Mat3) * ((U : Mat3) * (U : Mat3)ᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = (D : Mat3) := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]
      apply Subtype.ext; dsimp only
      calc (Υtilde B D : Mat3)
          = (Υtilde (conjSym3 (U : Mat3) (bOf B)) (conjSym3 (U : Mat3) Dbar) : Mat3) := by
              rw [← hBU, hD_restore]
        _ = (U : Mat3) * (Υtilde (bOf B) Dbar : Mat3) * (U : Mat3)ᵀ :=
              (isIsotropicRelativeSpin_iff _).mp hmat.1 U _ hb_pos Dbar
        _ = (U : Mat3) * (materialRelativeSpin3 (wOf B).1 (wOf B).2.1 (wOf B).2.2
              (bOf B) Dbar : Mat3) * (U : Mat3)ᵀ := by rw [hb_eq Dbar]
        _ = (materialRelativeSpin3 (wOf B).1 (wOf B).2.1 (wOf B).2.2 B D : Mat3) := by
              rw [← coe_materialRelativeSpin3_conjSym3, ← hBU, hD_restore]
  · have h3 := isMaterialRelativeSpin_materialRelativeSpin3 h1 h2 h3 hh1 hh2 hh3
    refine ⟨(isIsotropicRelativeSpin_iff _).mpr fun Q B hB D ↦ ?_, fun B hB ↦ ?_,
      fun B hB α hα D ↦ ?_⟩
    · rw [heq _ ((conjSym3_mem_symPosDef3_iff Q B).mpr hB), heq B hB]
      exact (isIsotropicRelativeSpin_iff _).mp h3.1 Q B hB D
    · obtain ⟨L, hL⟩ := h3.2.1 B hB; exact ⟨L, fun D ↦ (heq B hB D).trans (hL D)⟩
    · have hαB : α • B ∈ SymPosDef3 := by
        rw [mem_symPosDef3_iff]
        exact (((mem_symPosDef3_iff B).mp hB).smul hα : (α • (B : Mat3)).PosDef)
      rw [heq _ hαB, heq B hB]; exact h3.2.2 B hB α hα D

/-! ### Section 2.1: Induced Stiffness Tensor `𝔸°(B)`, Commutator Form, and Major Symmetry -/

/-- Fourth-order stiffness operator `𝔸°(B) : Sym3 →ₗ[ℝ] Sym3` associated with the three-term
material spin `materialRelativeSpin3 ν₁ ν₂ ν₃ B`. -/
noncomputable def materialStiffnessOp (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) : Sym3 →ₗ[ℝ] Sym3 where
  toFun D := leftCauchyGreenStep B D 0 +
    mkSym3_commutator_skew B (materialRelativeSpin3 ν₁ ν₂ ν₃ B D)
  map_add' D₁ D₂ := Subtype.ext <| by
    have hlin : materialRelativeSpin3 ν₁ ν₂ ν₃ B (D₁ + D₂) =
        materialRelativeSpin3 ν₁ ν₂ ν₃ B D₁ + materialRelativeSpin3 ν₁ ν₂ ν₃ B D₂ :=
      (materialRelativeSpin3Lin ν₁ ν₂ ν₃ B).map_add D₁ D₂
    simp only [AddSubgroup.coe_add, coe_leftCauchyGreenStep, coe_mkSym3_commutator_skew, hlin,
      AddSubgroup.coe_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero, Matrix.mul_add,
      Matrix.add_mul]; abel
  map_smul' c D := Subtype.ext <| by
    have hcoeS (X : Sym3) : ((c • X : Sym3) : Mat3) = c • (X : Mat3) := rfl
    have hcoeK (X : Skew3) : ((c • X : Skew3) : Mat3) = c • (X : Mat3) := rfl
    have hlin : materialRelativeSpin3 ν₁ ν₂ ν₃ B (c • D) = c • materialRelativeSpin3 ν₁ ν₂ ν₃ B D :=
      (materialRelativeSpin3Lin ν₁ ν₂ ν₃ B).map_smul c D
    rw [RingHom.id_apply, hcoeS]
    simp only [AddSubgroup.coe_add, coe_leftCauchyGreenStep, coe_mkSym3_commutator_skew, hlin,
      hcoeS, hcoeK, AddSubgroup.coe_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

theorem materialStiffnessOp_def (ν₁ ν₂ ν₃ : ℝ) (B D : Sym3) :
    materialStiffnessOp ν₁ ν₂ ν₃ B D = leftCauchyGreenStep B D 0 +
      mkSym3_commutator_skew B (materialRelativeSpin3 ν₁ ν₂ ν₃ B D) := by rfl

/-- Commutator-spin expansion of `materialStiffnessOp`. -/
theorem coe_materialStiffnessOp_eq_commutator_spin (ν₁ ν₂ ν₃ : ℝ) (B D : Sym3) :
    (materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3) =
      (D : Mat3) * (B : Mat3) + (B : Mat3) * (D : Mat3) +
        ((B : Mat3) * (materialRelativeSpin3 ν₁ ν₂ ν₃ B D : Mat3) -
          (materialRelativeSpin3 ν₁ ν₂ ν₃ B D : Mat3) * (B : Mat3)) := by
  rw [materialStiffnessOp_def, AddSubgroup.coe_add, coe_leftCauchyGreenStep,
    coe_mkSym3_commutator_skew, AddSubgroup.coe_zero, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, sub_zero]

@[simp, grind =] theorem coe_materialStiffnessOp_apply (ν₁ ν₂ ν₃ : ℝ) (B D : Sym3) :
    (materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3) =
      (D : Mat3) * (B : Mat3) + (B : Mat3) * (D : Mat3) +
        ν₁ • ((B : Mat3) * (skewPartSkew3 ((B : Mat3) * (D : Mat3)) : Mat3) -
          (skewPartSkew3 ((B : Mat3) * (D : Mat3)) : Mat3) * (B : Mat3)) +
        ν₂ • ((B : Mat3) * (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3)) : Mat3) -
          (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3)) : Mat3) * (B : Mat3)) +
        ν₃ • ((B : Mat3) * (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3)) : Mat3) -
          (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3)) : Mat3) * (B : Mat3)) := by
  rw [coe_materialStiffnessOp_eq_commutator_spin, coe_materialRelativeSpin3_eq_sum]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel

/-- Minor-symmetric extension of `materialStiffnessOp ν₁ ν₂ ν₃ B` to `Mat3 →ₗ[ℝ] Mat3`. -/
noncomputable def materialStiffnessMatOp (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) : Mat3 →ₗ[ℝ] Mat3 where
  toFun X := (materialStiffnessOp ν₁ ν₂ ν₃ B (symPartCLM X) : Mat3)
  map_add' X Y := by rw [map_add, map_add, AddSubgroup.coe_add]
  map_smul' c X := by rw [map_smul, map_smul, RingHom.id_apply]; rfl

theorem materialStiffnessMatOp_def (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) (X : Mat3) :
    materialStiffnessMatOp ν₁ ν₂ ν₃ B X =
      (materialStiffnessOp ν₁ ν₂ ν₃ B (symPartCLM X) : Mat3) := by rfl

@[simp, grind =] theorem materialStiffnessMatOp_apply (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) (X : Mat3) :
    materialStiffnessMatOp ν₁ ν₂ ν₃ B X =
      (materialStiffnessOp ν₁ ν₂ ν₃ B (symPartSym3 X) : Mat3) := by
  rw [materialStiffnessMatOp_def, symPartCLM_apply]

/-- Evaluation of `materialStiffnessMatOp` on a coerced `Sym3` tensor. -/
@[grind =] theorem materialStiffnessMatOp_coe_sym3 (ν₁ ν₂ ν₃ : ℝ) (B D : Sym3) :
    materialStiffnessMatOp ν₁ ν₂ ν₃ B (D : Mat3) = (materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3) := by
  rw [materialStiffnessMatOp_apply, symPartSym3_coe]

/-- Minor symmetry `IsMinorSymmetric` of the fourth-order operator `materialStiffnessMatOp`. -/
theorem isMinorSymmetric_materialStiffnessMatOp (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    IsMinorSymmetric (materialStiffnessMatOp ν₁ ν₂ ν₃ B) := by
  rw [isMinorSymmetric_iff_mapsTo_and_skew_eq_zero]
  refine ⟨fun S _ ↦ sym3_coe_isSymm _, fun Ω hΩ ↦ ?_⟩
  have hsym0 : symPartSym3 Ω = 0 := Subtype.ext <| by
    rw [coe_symPartSym3, AddSubgroup.coe_zero]
    exact Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hΩ
  rw [materialStiffnessMatOp_apply, hsym0, map_zero, AddSubgroup.coe_zero]

/-- Along any differentiable invertible motion `F`, the corotational derivative of `B = F Fᵀ`
with spin `W + materialRelativeSpin3 ν₁ ν₂ ν₃ B D` equals `materialStiffnessOp ν₁ ν₂ ν₃ B D`. -/
theorem corotationalRate_leftCauchyGreen_materialSpin (ν₁ ν₂ ν₃ : Sym3 → ℝ)
    {F : ℝ → Mat3} {t : ℝ} (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) :
    let B := fun s ↦ leftCauchyGreenSym3 (F s)
    let D := eulerianStretching F
    let Ω := fun s ↦ (vorticity F s : Mat3) +
      (materialRelativeSpin3 (ν₁ (B s)) (ν₂ (B s)) (ν₃ (B s)) (B s) (D s) : Mat3)
    corotationalRate Ω (fun s ↦ leftCauchyGreen (F s)) t =
      (materialStiffnessOp (ν₁ (B t)) (ν₂ (B t)) (ν₃ (B t)) (B t) (D t) : Mat3) := by
  intro B D Ω
  have hzj := zarembaJaumannRate_leftCauchyGreen hF hdet
  rw [zarembaJaumannRate_apply] at hzj
  set M := (materialRelativeSpin3 (ν₁ (B t)) (ν₂ (B t)) (ν₃ (B t)) (B t) (D t) : Mat3)
  rw [corotationalRate_apply, coe_materialStiffnessOp_eq_commutator_spin]
  dsimp only [B, D, Ω]
  rw [coe_leftCauchyGreenSym3, vorticity_apply, coe_skewPartSkew3, ← hzj, Matrix.mul_add,
    Matrix.add_mul]
  abel

/-- Counterexample to the literal third term `B² sk(B D B) - sk(B² D B) B` printed at
`pos_cor_1_2509.tex:1089` (`\eqref{eqAAb}`): since `B D B` is symmetric, `sk(B D B) = 0`, so
the literal formula is neither symmetric nor equal to `materialStiffnessOp 0 0 1 B D`. -/
theorem errata_eqAAb_nu3_disproof :
    let B : Sym3 := diagSym3 ![2, 1, 1]
    let D : Sym3 := sym6CoordInv (Pi.single 3 1)
    let literalOp : Mat3 := (D : Mat3) * (B : Mat3) + (B : Mat3) * (D : Mat3) +
      ((B : Mat3) ^ 2 * (skewPartSkew3 ((B : Mat3) * (D : Mat3) * (B : Mat3)) : Mat3) -
        (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3)) : Mat3) * (B : Mat3))
    B ∈ SymPosDef3 ∧ D ≠ 0 ∧
      (skewPartSkew3 ((B : Mat3) * (D : Mat3) * (B : Mat3)) : Mat3) = 0 ∧
      ¬ literalOp.IsSymm ∧ literalOp ≠ (materialStiffnessOp 0 0 1 B D : Mat3) := by
  intro B D literalOp
  have hB : B ∈ SymPosDef3 := (diagSym3_mem_symPosDef3_iff _).mpr fun i ↦ by
    fin_cases i <;> norm_num
  have hD : D ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (congrArg Subtype.val h0) 0) 1
    simp [D, coe_sym6CoordInv] at h
  have hsym_BDB : ((B : Mat3) * (D : Mat3) * (B : Mat3)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, sym3_coe_transpose,
      sym3_coe_transpose, Matrix.mul_assoc]
  have hsk0 : (skewPartSkew3 ((B : Mat3) * (D : Mat3) * (B : Mat3)) : Mat3) = 0 := by
    rw [coe_skewPartSkew3, Matrix.infinitesimalRotation_eq_zero_of_isSymm hsym_BDB]
  have hD_mat : (D : Mat3) = !![0, 1, 0; 1, 0, 0; 0, 0, 0] := by
    dsimp only [D]; rw [coe_sym6CoordInv]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB_mat : (B : Mat3) = Matrix.diagonal ![2, 1, 1] := by rw [coe_diagSym3]
  have hlit01 : literalOp 0 1 = 2 := by
    dsimp only [literalOp]; rw [hsk0, Matrix.mul_zero, zero_sub]
    rw [coe_skewPartSkew3, Matrix.infinitesimalRotation_def, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_pow, sym3_coe_transpose, sym3_coe_transpose,
      hB_mat, hD_mat, sq, Matrix.diagonal_mul_diagonal]
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vecMul_diagonal]
    norm_num
  have hlit10 : literalOp 1 0 = 5 := by
    dsimp only [literalOp]; rw [hsk0, Matrix.mul_zero, zero_sub]
    rw [coe_skewPartSkew3, Matrix.infinitesimalRotation_def, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_pow, sym3_coe_transpose, sym3_coe_transpose,
      hB_mat, hD_mat, sq, Matrix.diagonal_mul_diagonal]
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vecMul_diagonal]
    norm_num
  have hnotSym : ¬ literalOp.IsSymm := fun hs ↦ by
    have h01 := congrFun (congrFun hs.eq 0) 1; rw [Matrix.transpose_apply, hlit10, hlit01] at h01
    norm_num at h01
  have hne : literalOp ≠ (materialStiffnessOp 0 0 1 B D : Mat3) := fun heq ↦
    hnotSym (heq ▸ sym3_coe_isSymm _)
  exact ⟨hB, hD, hsk0, hnotSym, hne⟩

/-- First commutator identity `sk(B D) = (1 / 2) [B, D]` for `B, D : Sym3`. -/
theorem coe_skewPartSkew3_mul_sym3 (B D : Sym3) :
    (skewPartSkew3 ((B : Mat3) * (D : Mat3)) : Mat3) =
      (1 / 2 : ℝ) • Matrix.adCommutator (B : Mat3) (D : Mat3) := by
  rw [coe_skewPartSkew3, Matrix.infinitesimalRotation_def, Matrix.transpose_mul,
    sym3_coe_transpose, sym3_coe_transpose, Matrix.adCommutator_apply]

/-- Second commutator identity `sk(B² D) = (1 / 2) (B [B, D] + [B, D] B)` for `B, D : Sym3`. -/
theorem coe_skewPartSkew3_sq_mul_sym3 (B D : Sym3) :
    (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3)) : Mat3) =
      (1 / 2 : ℝ) • ((B : Mat3) * Matrix.adCommutator (B : Mat3) (D : Mat3) +
        Matrix.adCommutator (B : Mat3) (D : Mat3) * (B : Mat3)) := by
  rw [coe_skewPartSkew3, Matrix.infinitesimalRotation_def, Matrix.transpose_mul,
    Matrix.transpose_pow, sym3_coe_transpose, sym3_coe_transpose, Matrix.adCommutator_apply]
  congr 1; simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel

/-- Third commutator identity `sk(B² D B) = (1 / 2) B [B, D] B` for `B, D : Sym3`. -/
theorem coe_skewPartSkew3_sq_mul_sym3_mul (B D : Sym3) :
    (skewPartSkew3 ((B : Mat3) ^ 2 * (D : Mat3) * (B : Mat3)) : Mat3) =
      (1 / 2 : ℝ) • ((B : Mat3) * Matrix.adCommutator (B : Mat3) (D : Mat3) * (B : Mat3)) := by
  rw [coe_skewPartSkew3, Matrix.infinitesimalRotation_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_pow, sym3_coe_transpose, sym3_coe_transpose,
    Matrix.adCommutator_apply]
  congr 1; simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Commutator-bracket representation of `𝔸°(B).D` in terms of `[B, D]`. -/
theorem coe_materialStiffnessOp_eq_adCommutator (ν₁ ν₂ ν₃ : ℝ) (B D : Sym3) :
    (materialStiffnessOp ν₁ ν₂ ν₃ B D : Mat3) =
      (D : Mat3) * (B : Mat3) + (B : Mat3) * (D : Mat3) +
        (ν₁ / 2) • ((B : Mat3) * Matrix.adCommutator (B : Mat3) (D : Mat3) -
          Matrix.adCommutator (B : Mat3) (D : Mat3) * (B : Mat3)) +
        (ν₂ / 2) • ((B : Mat3) ^ 2 * Matrix.adCommutator (B : Mat3) (D : Mat3) -
          Matrix.adCommutator (B : Mat3) (D : Mat3) * (B : Mat3) ^ 2) +
        (ν₃ / 2) • ((B : Mat3) ^ 2 * Matrix.adCommutator (B : Mat3) (D : Mat3) * (B : Mat3) -
          (B : Mat3) * Matrix.adCommutator (B : Mat3) (D : Mat3) * (B : Mat3) ^ 2) := by
  rw [coe_materialStiffnessOp_apply, coe_skewPartSkew3_mul_sym3, coe_skewPartSkew3_sq_mul_sym3,
    coe_skewPartSkew3_sq_mul_sym3_mul]
  set C := Matrix.adCommutator (B : Mat3) (D : Mat3)
  have h1 : ν₁ • ((B : Mat3) * ((1 / 2 : ℝ) • C) - ((1 / 2 : ℝ) • C) * (B : Mat3)) =
      (ν₁ / 2) • ((B : Mat3) * C - C * (B : Mat3)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul]; ring_nf
  have h2 : ν₂ • ((B : Mat3) * ((1 / 2 : ℝ) • ((B : Mat3) * C + C * (B : Mat3))) -
        ((1 / 2 : ℝ) • ((B : Mat3) * C + C * (B : Mat3))) * (B : Mat3)) =
      (ν₂ / 2) • ((B : Mat3) ^ 2 * C - C * (B : Mat3) ^ 2) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul,
      show ν₂ * (1 / 2 : ℝ) = ν₂ / 2 by ring]; congr 1
    simp only [sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
  have h3 : ν₃ • ((B : Mat3) * ((1 / 2 : ℝ) • ((B : Mat3) * C * (B : Mat3))) -
        ((1 / 2 : ℝ) • ((B : Mat3) * C * (B : Mat3))) * (B : Mat3)) =
      (ν₃ / 2) • ((B : Mat3) ^ 2 * C * (B : Mat3) - (B : Mat3) * C * (B : Mat3) ^ 2) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul,
      show ν₃ * (1 / 2 : ℝ) = ν₃ / 2 by ring]; congr 1
    simp only [sq, Matrix.mul_assoc]
  rw [h1, h2, h3]

/-- At `ν₁ = ν₂ = ν₃ = 0`, `materialStiffnessOp` recovers the Zaremba–Jaumann form `B D + D B`. -/
@[grind =] theorem coe_materialStiffnessOp_zero (B D : Sym3) :
    (materialStiffnessOp 0 0 0 B D : Mat3) =
      (B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3) := by
  rw [coe_materialStiffnessOp_apply]; simp [add_comm]

/-- Infinitesimal orthogonal equivariance of any differentiable `IsIsotropicOnPosDef` tensor map:
`D_B σ(B)[B Ω - Ω B] = σ(B) Ω - Ω σ(B)` for all `B ∈ SymPosDef3` and `Ω : Skew3`. -/
theorem fderiv_isotropicOnPosDef_commutator_skew {σ : Sym3 → Sym3}
    (hiso : IsIsotropicOnPosDef σ) {B : Sym3} (hB : B ∈ SymPosDef3)
    (hdiff : DifferentiableAt ℝ σ B) (Ω : Skew3) :
    (fderiv ℝ σ B (mkSym3_commutator_skew B Ω) : Mat3) =
      (σ B : Mat3) * (Ω : Mat3) - (Ω : Mat3) * (σ B : Mat3) := by
  have h := isotropicOnPosDef_commutator_eq_fderiv hiso hB hdiff (-Ω)
  have harg : symPartSym3 (((-Ω : Skew3) : Mat3) * (B : Mat3) -
      (B : Mat3) * ((-Ω : Skew3) : Mat3)) = mkSym3_commutator_skew B Ω := Subtype.ext <| by
    rw [coe_symPartSym3, coe_mkSym3_commutator_skew, AddSubgroup.coe_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_sub_neg]
    exact Matrix.infinitesimalStrain_eq_self_of_isSymm (isSymm_mul_skew_sub_skew_mul B Ω)
  rw [harg, AddSubgroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_sub_neg] at h
  exact h.symm

private lemma mat3_deriv_eq {f : ℝ → Mat3} {f' : Mat3} {t : ℝ} (h : HasDerivAt f f' t) :
    deriv f t = f' := h.deriv

/-- Chain-rule formula `D°/Dt[σ(B)] = D_B σ(B)[D°/Dt[B]]` for any differentiable isotropic
tensor function `σ` on `SymPosDef3` and any skew-symmetric spin curve `Ω`. -/
theorem corotationalRate_isotropic_eq_fderiv {σ : Sym3 → Sym3} (hiso : IsIsotropicOnPosDef σ)
    {B : ℝ → Sym3} {B' : Sym3} {t : ℝ} (hB : B t ∈ SymPosDef3) (hBderiv : HasDerivAt B B' t)
    (hdiff : DifferentiableAt ℝ σ (B t)) (Ω : ℝ → Skew3) :
    let Bstep : Sym3 := B' + mkSym3_commutator_skew (B t) (Ω t)
    corotationalRate (fun s ↦ (Ω s : Mat3)) (fun s ↦ (σ (B s) : Mat3)) t =
      (fderiv ℝ σ (B t) Bstep : Mat3) := by
  intro Bstep
  have hσ_curve : HasDerivAt (fun s ↦ (σ (B s) : Mat3)) (fderiv ℝ σ (B t) B' : Mat3) t :=
    (hasDerivAt_coe_of_sym3 (hdiff.hasFDerivAt.comp_hasDerivAt t hBderiv))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [corotationalRate_apply, mat3_deriv_eq hσ_curve, add_sub_assoc,
    ← fderiv_isotropicOnPosDef_commutator_skew hiso hB hdiff (Ω t), ← AddSubgroup.coe_add,
    ← map_add]

/-- Semi-explicit tangent stress stiffness identity `D°/Dt[σ(B)] = D_B σ(B)[𝔸°(B) D]` along any
differentiable invertible motion `F` for arbitrary differentiable `IsIsotropicOnPosDef σ`. -/
theorem corotationalRate_isotropic_leftCauchyGreen_eq_fderiv_materialStiffnessOp
    (ν₁ ν₂ ν₃ : Sym3 → ℝ) {σ : Sym3 → Sym3} (hiso : IsIsotropicOnPosDef σ)
    {F : ℝ → Mat3} {t : ℝ} (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0)
    (hdiff : DifferentiableAt ℝ σ (leftCauchyGreenSym3 (F t))) :
    let B := fun s ↦ leftCauchyGreenSym3 (F s)
    let D := eulerianStretching F
    let Ω := fun s ↦ vorticity F s +
      materialRelativeSpin3 (ν₁ (B s)) (ν₂ (B s)) (ν₃ (B s)) (B s) (D s)
    corotationalRate (fun s ↦ (Ω s : Mat3)) (fun s ↦ (σ (B s) : Mat3)) t =
      (fderiv ℝ σ (B t)
        (materialStiffnessOp (ν₁ (B t)) (ν₂ (B t)) (ν₃ (B t)) (B t) (D t)) : Mat3) := by
  intro B D Ω
  obtain ⟨hB_mat, hB_dec⟩ := hasDerivAt_leftCauchyGreen hF.hasDerivAt hdet
  have hB_coe : HasDerivAt (fun s ↦ (B s : Mat3))
      (leftCauchyGreenStep (B t) (D t) (vorticity F t) : Mat3) t := by
    refine (hB_mat.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      coe_leftCauchyGreenSym3 (F s))).congr_deriv ?_
    dsimp only [B, D]
    rw [hB_dec, coe_leftCauchyGreenStep, coe_leftCauchyGreenSym3, eulerianStretching_apply,
      vorticity_apply, coe_symPartSym3, coe_skewPartSkew3, velocityGradient_apply]; rfl
  have hBt_pos : B t ∈ SymPosDef3 := (leftCauchyGreenSym3_mem_symPosDef3_iff (F t)).mpr hdet
  have hstep_eq : leftCauchyGreenStep (B t) (D t) (vorticity F t) +
      mkSym3_commutator_skew (B t) (Ω t) =
      materialStiffnessOp (ν₁ (B t)) (ν₂ (B t)) (ν₃ (B t)) (B t) (D t) := Subtype.ext <| by
    dsimp only [Ω]
    rw [AddSubgroup.coe_add, coe_leftCauchyGreenStep, coe_mkSym3_commutator_skew,
      AddSubgroup.coe_add, coe_materialStiffnessOp_eq_commutator_spin, Matrix.mul_add,
      Matrix.add_mul]; abel
  have hmain := corotationalRate_isotropic_eq_fderiv hiso hBt_pos (hasDerivAt_sym3_of_coe hB_coe)
    hdiff Ω
  dsimp only at hmain; rwa [hstep_eq] at hmain

/-- Logarithmic chain-rule decomposition `D_B (σ̂ ∘ log)(B)[𝔸°(B) D] =
D_{log B} σ̂(log B)[D_B log B[𝔸°(B) D]]` on `SymPosDef3`. -/
theorem fderiv_comp_log_materialStiffnessOp (ν₁ ν₂ ν₃ : ℝ) {σhat : Sym3 → Sym3} {B : Sym3}
    (hB : B ∈ SymPosDef3) (hσhat : DifferentiableAt ℝ σhat (primarySymFun Real.log B)) (D : Sym3) :
    fderiv ℝ (σhat ∘ primarySymFun Real.log) B (materialStiffnessOp ν₁ ν₂ ν₃ B D) =
      fderiv ℝ σhat (primarySymFun Real.log B)
        (fderiv ℝ (primarySymFun Real.log) B (materialStiffnessOp ν₁ ν₂ ν₃ B D)) := by
  have hlog : DifferentiableAt ℝ (primarySymFun Real.log) B :=
    (hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
      ((Real.contDiffOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne').of_le le_top)
      (spectrum_subset_Ioi_of_mem_symPosDef3 hB)).differentiableAt
  exact congrFun (congrArg DFunLike.coe
    (hσhat.hasFDerivAt.comp B hlog.hasFDerivAt).fderiv) (materialStiffnessOp ν₁ ν₂ ν₃ B D)

/-- Commutator compatibility `[B, [B², D]] = [B², [B, D]]`. -/
theorem adCommutator_adCommutator_sq (B D : Mat3) :
    Matrix.adCommutator B (Matrix.adCommutator (B ^ 2) D) =
      Matrix.adCommutator (B ^ 2) (Matrix.adCommutator B D) := by
  simp only [Matrix.adCommutator_apply, sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel

/-- Sandwich commutator identity `[B, B D B] = B [B, D] B`. -/
theorem adCommutator_mul_self_right (B D : Mat3) :
    Matrix.adCommutator B (B * D * B) = B * Matrix.adCommutator B D * B := by
  simp only [Matrix.adCommutator_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- **Major Symmetry of `𝔸°(B)`.** For all weights `ν₁, ν₂, ν₃ : ℝ` and all `B : Sym3`, the
fourth-order stiffness operator `materialStiffnessOp ν₁ ν₂ ν₃ B` is Frobenius self-adjoint on
`Sym3`. -/
theorem isMajorSymmetric_materialStiffnessOp (ν₁ ν₂ ν₃ : ℝ) (B : Sym3) :
    IsMajorSymmetric (materialStiffnessOp ν₁ ν₂ ν₃ B) := by
  rw [isMajorSymmetric_iff]; intro D₁ D₂
  have hB : (B : Mat3).IsSymm := sym3_coe_isSymm B
  have hB2 : ((B : Mat3) ^ 2).IsSymm := by
    rw [Matrix.IsSymm, sq, Matrix.transpose_mul, sym3_coe_transpose]
  have hp0 : ⟪(D₁ : Mat3) * (B : Mat3), (D₂ : Mat3)⟫_ℝ +
      ⟪(B : Mat3) * (D₁ : Mat3), (D₂ : Mat3)⟫_ℝ =
      ⟪(D₂ : Mat3) * (B : Mat3), (D₁ : Mat3)⟫_ℝ +
      ⟪(B : Mat3) * (D₂ : Mat3), (D₁ : Mat3)⟫_ℝ := by
    simp only [frobenius_inner_mat3_eq_trace_transpose_mul, Matrix.transpose_mul,
      sym3_coe_transpose]
    have ht1 : ((B : Mat3) * (D₁ : Mat3) * (D₂ : Mat3)).trace =
        ((D₂ : Mat3) * (B : Mat3) * (D₁ : Mat3)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have ht2 : ((D₁ : Mat3) * (B : Mat3) * (D₂ : Mat3)).trace =
        ((B : Mat3) * (D₂ : Mat3) * (D₁ : Mat3)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    linarith
  have hp1 (X Y : Mat3) :
      ⟪Matrix.adCommutator (B : Mat3) (Matrix.adCommutator (B : Mat3) X), Y⟫_ℝ =
        ⟪Matrix.adCommutator (B : Mat3) (Matrix.adCommutator (B : Mat3) Y), X⟫_ℝ := by
    rw [Matrix.frobenius_inner_adCommutator_left_of_isSymm hB, real_inner_comm,
      ← Matrix.frobenius_inner_adCommutator_left_of_isSymm hB]
  have hp2 :
      ⟪Matrix.adCommutator ((B : Mat3) ^ 2) (Matrix.adCommutator (B : Mat3) (D₁ : Mat3)),
          (D₂ : Mat3)⟫_ℝ =
        ⟪Matrix.adCommutator ((B : Mat3) ^ 2) (Matrix.adCommutator (B : Mat3) (D₂ : Mat3)),
          (D₁ : Mat3)⟫_ℝ := by
    rw [Matrix.frobenius_inner_adCommutator_left_of_isSymm hB2,
      Matrix.frobenius_inner_adCommutator_left_of_isSymm hB, adCommutator_adCommutator_sq,
      real_inner_comm]
  have hsand (X Y : Mat3) : ⟪(B : Mat3) * X * (B : Mat3), Y⟫_ℝ =
      ⟪X, (B : Mat3) * Y * (B : Mat3)⟫_ℝ := by
    rw [frobenius_inner_mat3_eq_trace_transpose_mul, frobenius_inner_mat3_eq_trace_transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, sym3_coe_transpose]
    rw [show (B : Mat3) * (Xᵀ * (B : Mat3)) * Y = (B : Mat3) * (Xᵀ * (B : Mat3) * Y) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have h3_rew (D : Sym3) :
      (B : Mat3) ^ 2 * Matrix.adCommutator (B : Mat3) (D : Mat3) * (B : Mat3) -
          (B : Mat3) * Matrix.adCommutator (B : Mat3) (D : Mat3) * (B : Mat3) ^ 2 =
        (B : Mat3) * Matrix.adCommutator (B : Mat3)
          (Matrix.adCommutator (B : Mat3) (D : Mat3)) * (B : Mat3) := by
    simp only [Matrix.adCommutator_apply, sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hp3 :
      ⟪(B : Mat3) ^ 2 * Matrix.adCommutator (B : Mat3) (D₁ : Mat3) * (B : Mat3) -
          (B : Mat3) * Matrix.adCommutator (B : Mat3) (D₁ : Mat3) * (B : Mat3) ^ 2,
          (D₂ : Mat3)⟫_ℝ =
        ⟪(B : Mat3) ^ 2 * Matrix.adCommutator (B : Mat3) (D₂ : Mat3) * (B : Mat3) -
          (B : Mat3) * Matrix.adCommutator (B : Mat3) (D₂ : Mat3) * (B : Mat3) ^ 2,
          (D₁ : Mat3)⟫_ℝ := by
    rw [h3_rew D₁, h3_rew D₂, hsand, hp1 _ ((B : Mat3) * (D₂ : Mat3) * (B : Mat3)),
      adCommutator_mul_self_right, adCommutator_mul_self_right]
  rw [coe_materialStiffnessOp_eq_adCommutator, coe_materialStiffnessOp_eq_adCommutator]
  simp only [← Matrix.adCommutator_apply (B : Mat3) (Matrix.adCommutator _ _),
    ← Matrix.adCommutator_apply ((B : Mat3) ^ 2) (Matrix.adCommutator _ _),
    inner_add_left, Matrix.frobenius_inner_smul_left]
  rw [hp0, hp1 (D₁ : Mat3) (D₂ : Mat3), hp2, hp3]

end Papers.arxiv_2409_19707
