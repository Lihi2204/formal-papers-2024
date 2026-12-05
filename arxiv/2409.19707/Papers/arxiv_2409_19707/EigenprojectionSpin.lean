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


public import Papers.arxiv_2409_19707.PrincipalEigenprojections

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Eigenprojection Material Spins and Stiffness Operator `𝔸°(B)`

Coaxial/orthogonal tensor splitting, kinematic stretch-rate identities, Xiao–Bruhns–Meyers
eigenprojection material spins, three-term bridge, and spectral representation of `𝔸°(B)`
(Sections 3.0–3.2, `\eqref{7-a}`–`\eqref{24}` of `arXiv:2409.19707v1`), formalized under standard
Lean axioms.

## Source correspondence

- Section 3.0 (`pos_cor_1_2509.tex`, `\eqref{7-a}`–`\eqref{9-a}`): `coaxialPart`,
  `orthogonalPart`, `eq_coaxialPart_add_orthogonalPart`, `coaxialPart_self`,
  `coe_coaxialPart_mul_comm`, `inner_coaxialPart_orthogonalPart_eq_zero`,
  `inner_orthogonalPart_self_eq_zero`, `deriv_principalStretch_along_spectral_motion`,
  `projector_mul_eulerianStretching_mul_projector`.
- Section 3.1 (`pos_cor_1_2509.tex`, `\eqref{10}`–`\eqref{12}`): `IsEigenSpinKernel`,
  `eigenRelativeSpin`, `isMaterialRelativeSpin_eigenRelativeSpin`,
  `materialRelativeSpin3_eq_eigenRelativeSpin`.
- Section 3.2 (`pos_cor_1_2509.tex`, `\eqref{17}`–`\eqref{24}`): `eigenStiffnessOp`,
  `commutator_eigenRelativeSpin_eq_sum`, `coe_eigenStiffnessOp_of_antisymm`,
  `corotationalRate_leftCauchyGreen_eigenSpin`, `eigenStiffnessMatOp`,
  `eigenStiffnessMatOp_eq_symTensorProd`, `isMinorSymmetric_eigenStiffnessMatOp`,
  `isMajorSymmetric_eigenStiffnessOp`, `eigenZCoeff`, `anticommutator_eq_coaxial_add_orthogonal`,
  `coe_eigenStiffnessOp_eq_coaxial_add_eigenZCoeff`,
  `coe_eigenStiffnessOp_eq_stretchRate_add_eigenZCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Helpers -/

private def mkSym3 (M : Mat3) (hM : Mᵀ = M) : Sym3 := ⟨M, mem_selfAdjoint_mat3_iff.mpr hM⟩
private lemma coe_smul_sym3 (c : ℝ) (X : Sym3) : ((c • X : Sym3) : Mat3) = c • (X : Mat3) := rfl
private lemma coe_smul_skew3 (c : ℝ) (X : Skew3) : ((c • X : Skew3) : Mat3) = c • (X : Mat3) := rfl
private lemma frob_smul_left (r : ℝ) (X Y : Mat3) : ⟪r • X, Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r X Y
private lemma frob_smul_right (r : ℝ) (X Y : Mat3) : ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frob_smul_left, real_inner_comm]

private lemma conj_transpose_mat3_mul (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X Y : Mat3) :
    ((Q : Mat3)ᵀ * X * (Q : Mat3)) * ((Q : Mat3)ᵀ * Y * (Q : Mat3)) =
      (Q : Mat3)ᵀ * (X * Y) * (Q : Mat3) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Mat3) (Q : Mat3)ᵀ (Y * (Q : Mat3)),
    mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.one_mul]

private lemma conj_restore (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Mat3) :
    (Q : Mat3) * ((Q : Mat3)ᵀ * X * (Q : Mat3)) * (Q : Mat3)ᵀ = X := by
  have hQ := mem_orthogonalGroup_fin3_iff.mp Q.2
  simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul]; rw [Matrix.mul_assoc, hQ, Matrix.mul_one]

private lemma conj_transpose_restore (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Mat3) :
    (Q : Mat3)ᵀ * ((Q : Mat3) * X * (Q : Mat3)ᵀ) * (Q : Mat3) = X := by
  have hQ := mem_orthogonalGroup_fin3_iff'.mp Q.2
  simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul]; rw [Matrix.mul_assoc, hQ, Matrix.mul_one]

private lemma skew3_ext_of_conj (Q : Matrix.orthogonalGroup (Fin 3) ℝ) {X Y : Skew3}
    (h : (Q : Mat3)ᵀ * (X : Mat3) * (Q : Mat3) = (Q : Mat3)ᵀ * (Y : Mat3) * (Q : Mat3)) :
    X = Y := Subtype.ext <| by rw [← conj_restore Q (X : Mat3), ← conj_restore Q (Y : Mat3), h]

private lemma conj_orthogonal_mul (Q U : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Mat3) :
    ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3) * X *
      ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3)ᵀ =
      (Q : Mat3) * ((U : Mat3) * X * (U : Mat3)ᵀ) * (Q : Mat3)ᵀ := by
  rw [Submonoid.coe_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

private lemma smul_conj_diagonal (U : Matrix.orthogonalGroup (Fin 3) ℝ) (c : ℝ) (w : Fin 3 → ℝ) :
    c • ((U : Mat3) * Matrix.diagonal w * (U : Mat3)ᵀ) =
      (U : Mat3) * Matrix.diagonal (fun k ↦ c * w k) * (U : Mat3)ᵀ := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl

private lemma sum_univ_erase_swap {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (f : α → α → β) :
    ∑ i : α, ∑ j ∈ Finset.univ.erase i, f j i = ∑ i : α, ∑ j ∈ Finset.univ.erase i, f i j := by
  have herase (i : α) (g : α → β) :
      ∑ j ∈ Finset.univ.erase i, g j = ∑ j : α, if j ≠ i then g j else 0 := by
    rw [← Finset.filter_ne', Finset.sum_filter]
  simp_rw [herase]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma sum_erase_add {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (f g : α → α → β) :
    (∑ i : α, ∑ j ∈ Finset.univ.erase i, f i j) + (∑ i : α, ∑ j ∈ Finset.univ.erase i, g i j) =
      ∑ i : α, ∑ j ∈ Finset.univ.erase i, (f i j + g i j) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm

private lemma exists_orthogonal_coe_principalEigenvalues (V : Sym3) :
    ∃ U : Matrix.orthogonalGroup (Fin 3) ℝ,
      (V : Mat3) = (U : Mat3) * Matrix.diagonal (principalEigenvalues V) * (U : Mat3)ᵀ := by
  obtain ⟨U, hU⟩ := exists_orthogonal_conj_principalEigenvalues V
  exact ⟨U, by simpa only [coe_conjSym3, coe_diagSym3] using congrArg Subtype.val hU⟩

private lemma det_smul_one_sub_conj_diagonal (U : Matrix.orthogonalGroup (Fin 3) ℝ)
    (d : Fin 3 → ℝ) (x : ℝ) :
    (x • (1 : Mat3) - (U : Mat3) * Matrix.diagonal d * (U : Mat3)ᵀ).det =
      ∏ j : Fin 3, (x - d j) := by
  have hUU := mem_orthogonalGroup_fin3_iff.mp U.2
  have hdiag : Matrix.diagonal (fun j ↦ x - d j) = x • (1 : Mat3) - Matrix.diagonal d := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply_ne, Matrix.diagonal_apply_ne]
  have hsub : (U : Mat3) * Matrix.diagonal (fun j ↦ x - d j) * (U : Mat3)ᵀ =
      x • (1 : Mat3) - (U : Mat3) * Matrix.diagonal d * (U : Mat3)ᵀ := by
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU]
  have hdetU : (U : Mat3).det * (U : Mat3)ᵀ.det = 1 := by
    rw [← Matrix.det_mul, hUU, Matrix.det_one]
  rw [← hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul, Matrix.det_diagonal]

private lemma mem_distinctEigenvalueFinset_of_conj_diagonal {V : Sym3}
    {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {wv : Fin 3 → ℝ}
    (hV : (V : Mat3) = (Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ) (k : Fin 3) :
    wv k ∈ distinctEigenvalueFinset V := by
  obtain ⟨U, hUmat⟩ := exists_orthogonal_coe_principalEigenvalues V
  have hdet_eq : ∏ j : Fin 3, (wv k - principalEigenvalues V j) = ∏ j : Fin 3, (wv k - wv j) := by
    rw [← det_smul_one_sub_conj_diagonal U _ (wv k), ← hUmat, hV,
      det_smul_one_sub_conj_diagonal Q wv (wv k)]
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp
    (hdet_eq.trans (Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)))
  exact (mem_distinctEigenvalueFinset_iff V _).mpr ⟨j, (sub_eq_zero.mp hj).symm⟩

private lemma exists_distinctEigenvalue_eq_of_mem {V : Sym3} {x : ℝ}
    (hx : x ∈ distinctEigenvalueFinset V) :
    ∃ i : Fin (eigenIndex V), distinctEigenvalue V i = x := by
  have hrange : (distinctEigenvalueFinset V : Set ℝ) = Set.range (distinctEigenvalue V) := by
    rw [distinctEigenvalue_def]; exact (Finset.range_orderEmbOfFin _ _).symm
  change x ∈ Set.range (distinctEigenvalue V); rwa [← hrange]

private lemma mul_leftStretch_sandwich_proj {B : Sym3} (hB : B ∈ SymPosDef3) (X : Mat3)
    (i j : Fin (eigenIndex (leftStretchOfSym3 B))) :
    (B : Mat3) * ((eigenProjection (leftStretchOfSym3 B) i : Mat3) * X *
        (eigenProjection (leftStretchOfSym3 B) j : Mat3)) =
      (distinctEigenvalue (leftStretchOfSym3 B) i ^ 2) •
        ((eigenProjection (leftStretchOfSym3 B) i : Mat3) * X *
          (eigenProjection (leftStretchOfSym3 B) j : Mat3)) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_coe_eigenProjection_leftStretchOfSym3 hB i, Matrix.smul_mul, Matrix.smul_mul]

private lemma sandwich_proj_mul_leftStretch {B : Sym3} (hB : B ∈ SymPosDef3) (X : Mat3)
    (i j : Fin (eigenIndex (leftStretchOfSym3 B))) :
    ((eigenProjection (leftStretchOfSym3 B) i : Mat3) * X *
        (eigenProjection (leftStretchOfSym3 B) j : Mat3)) * (B : Mat3) =
      (distinctEigenvalue (leftStretchOfSym3 B) j ^ 2) •
        ((eigenProjection (leftStretchOfSym3 B) i : Mat3) * X *
          (eigenProjection (leftStretchOfSym3 B) j : Mat3)) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, coe_eigenProjection_leftStretchOfSym3_mul hB j,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]

/-! ### Coaxial and Orthogonal Tensor Decomposition and Kinematic Stretch Rate -/

/-- Coaxial projection `∑ i, V_i * H * V_i` of `H : Sym3` with respect to `V : Sym3`. -/
noncomputable def coaxialPart (V H : Sym3) : Sym3 :=
  mkSym3 (∑ i : Fin (eigenIndex V),
      (eigenProjection V i : Mat3) * (H : Mat3) * (eigenProjection V i : Mat3)) (by
    rw [Matrix.transpose_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_mul, Matrix.transpose_mul, sym3_coe_transpose, sym3_coe_transpose,
      Matrix.mul_assoc])
/-- Underlying `Mat3` expression of `coaxialPart V H`. -/
@[simp, grind =] theorem coe_coaxialPart (V H : Sym3) :
    (coaxialPart V H : Mat3) = ∑ i : Fin (eigenIndex V),
      (eigenProjection V i : Mat3) * (H : Mat3) * (eigenProjection V i : Mat3) := by rfl
/-- Unfolding lemma for `coaxialPart`. -/
theorem coaxialPart_def (V H : Sym3) : coaxialPart V H =
    ⟨∑ i : Fin (eigenIndex V),
      (eigenProjection V i : Mat3) * (H : Mat3) * (eigenProjection V i : Mat3),
      mem_selfAdjoint_mat3_iff.mpr (by
        have h := sym3_coe_transpose (coaxialPart V H); rwa [coe_coaxialPart] at h)⟩ := by rfl

/-- Orthogonal off-diagonal projection `∑_{i ≠ j} V_i * H * V_j` of `H : Sym3` relative to `V`. -/
noncomputable def orthogonalPart (V H : Sym3) : Sym3 :=
  mkSym3 (∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
      (eigenProjection V i : Mat3) * (H : Mat3) * (eigenProjection V j : Mat3)) (by
    rw [Matrix.transpose_sum]
    simp_rw [Matrix.transpose_sum, Matrix.transpose_mul, sym3_coe_transpose, Matrix.mul_assoc]
    exact sum_univ_erase_swap fun i j ↦
      (eigenProjection V i : Mat3) * ((H : Mat3) * (eigenProjection V j : Mat3)))
/-- Underlying `Mat3` expression of `orthogonalPart V H`. -/
@[simp, grind =] theorem coe_orthogonalPart (V H : Sym3) :
    (orthogonalPart V H : Mat3) = ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
      (eigenProjection V i : Mat3) * (H : Mat3) * (eigenProjection V j : Mat3) := by rfl
/-- Unfolding lemma for `orthogonalPart`. -/
theorem orthogonalPart_def (V H : Sym3) : orthogonalPart V H =
    ⟨∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
      (eigenProjection V i : Mat3) * (H : Mat3) * (eigenProjection V j : Mat3),
      mem_selfAdjoint_mat3_iff.mpr (by
        have h := sym3_coe_transpose (orthogonalPart V H); rwa [coe_orthogonalPart] at h)⟩ := by rfl

/-- Additive decomposition `H = coaxialPart V H + orthogonalPart V H` on `Sym3`. -/
theorem eq_coaxialPart_add_orthogonalPart (V H : Sym3) :
    H = coaxialPart V H + orthogonalPart V H :=
  Subtype.ext (mat3_eq_sum_diag_add_sum_offDiag_eigenProjection V (H : Mat3))

/-- Self-coaxiality `coaxialPart V V = V`. -/
@[simp, grind =] theorem coaxialPart_self (V : Sym3) : coaxialPart V V = V := Subtype.ext <| by
  rw [coe_coaxialPart]
  conv_rhs => rw [coe_eq_sum_distinctEigenvalue_smul_eigenProjection V]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_eigenProjection_mul, Matrix.smul_mul, coe_eigenProjection_mul_self]

/-- `coaxialPart V H` commutes with `V` (coaxiality). -/
theorem coe_coaxialPart_mul_comm (V H : Sym3) :
    (coaxialPart V H : Mat3) * (V : Mat3) = (V : Mat3) * (coaxialPart V H : Mat3) := by
  rw [coe_coaxialPart, Finset.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (eigenProjection V i : Mat3) * (H : Mat3) * (eigenProjection V i : Mat3) * (V : Mat3)
      = (eigenProjection V i : Mat3) * (H : Mat3) *
          ((eigenProjection V i : Mat3) * (V : Mat3)) := by simp only [Matrix.mul_assoc]
    _ = ((V : Mat3) * (eigenProjection V i : Mat3)) * (H : Mat3) *
          (eigenProjection V i : Mat3) := by
            rw [coe_eigenProjection_mul, mul_coe_eigenProjection, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.smul_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma inner_eigenProjection_sandwich_eq_zero (V : Sym3) (X Y : Mat3)
    {k i j : Fin (eigenIndex V)} (hij : i ≠ j) :
    ⟪(eigenProjection V k : Mat3) * X * (eigenProjection V k : Mat3),
      (eigenProjection V i : Mat3) * Y * (eigenProjection V j : Mat3)⟫_ℝ = 0 := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    sym3_coe_transpose]
  by_cases hki : k = i
  · subst hki
    rw [Matrix.trace_mul_comm ((eigenProjection V k : Mat3) * (Xᵀ * (eigenProjection V k : Mat3)))]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (eigenProjection V j : Mat3),
      coe_eigenProjection_mul_of_ne V hij.symm, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero, Matrix.trace_zero]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (eigenProjection V k : Mat3) (eigenProjection V i : Mat3),
      coe_eigenProjection_mul_of_ne V hki, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero, Matrix.trace_zero]

private lemma inner_sum_coax_offDiag_eq_zero (V : Sym3) (X Y : Mat3)
    (a : Fin (eigenIndex V) → ℝ) (b : Fin (eigenIndex V) → Fin (eigenIndex V) → ℝ) :
    ⟪∑ k : Fin (eigenIndex V), a k • ((eigenProjection V k : Mat3) * X *
        (eigenProjection V k : Mat3)),
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i, b i j •
        ((eigenProjection V i : Mat3) * Y * (eigenProjection V j : Mat3))⟫_ℝ = 0 := by
  rw [sum_inner]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [frob_smul_left, inner_sum, mul_eq_zero]; right
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [frob_smul_right, inner_eigenProjection_sandwich_eq_zero V _ _ (Finset.mem_erase.mp hj).1.symm,
    mul_zero]

/-- Frobenius orthogonality between `coaxialPart V H₁` and `orthogonalPart V H₂`. -/
theorem inner_coaxialPart_orthogonalPart_eq_zero (V H₁ H₂ : Sym3) :
    ⟪(coaxialPart V H₁ : Mat3), (orthogonalPart V H₂ : Mat3)⟫_ℝ = 0 := by
  simpa only [coe_coaxialPart, coe_orthogonalPart, one_smul] using
    inner_sum_coax_offDiag_eq_zero V (H₁ : Mat3) (H₂ : Mat3) (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ 1)

/-- Frobenius orthogonality `⟪orthogonalPart V H, V⟫ = 0` of `orthogonalPart V H` and `V`. -/
theorem inner_orthogonalPart_self_eq_zero (V H : Sym3) :
    ⟪(orthogonalPart V H : Mat3), (V : Mat3)⟫_ℝ = 0 := by
  have h := inner_coaxialPart_orthogonalPart_eq_zero V V H
  rwa [coaxialPart_self, real_inner_comm] at h

/-- Principal-axes matrix split into diagonal and off-diagonal parts. -/
theorem mat3_eq_diagonal_add_offDiag (d : Mat3) :
    d = Matrix.diagonal (fun i ↦ d i i) + Matrix.of (fun i j ↦ if i = j then 0 else d i j) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Principal-axes coordinate entry `(Qᵀ * D * Q) i j` as the contraction `⟨n_i, D *ᵥ n_j⟩`. -/
theorem conj_transpose_apply_eq_dotProduct_mulVec (Q D : Mat3) (i j : Fin 3) :
    (Qᵀ * D * Q) i j = dotProduct (fun r ↦ Q r i) (D *ᵥ fun r ↦ Q r j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring)

private lemma hasDerivAt_diagonal_mat3 (d d' : ℝ → Fin 3 → ℝ) (t : ℝ)
    (hd : ∀ k : Fin 3, HasDerivAt (fun s ↦ d s k) (d' t k) t) :
    HasDerivAt (fun s ↦ Matrix.diagonal (d s)) (Matrix.diagonal (d' t)) t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij; simpa only [Matrix.diagonal_apply_eq] using hd i
  · simpa only [Matrix.diagonal_apply_ne _ hij] using hasDerivAt_const t (0 : ℝ)

private lemma hasDerivAt_sq_fn {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * deriv f t) t := by
  convert (hf.hasDerivAt.pow 2) using 1; ring

private lemma infStrain_velGrad (F : ℝ → Mat3) (t : ℝ) :
    (deriv F t * (F t)⁻¹).infinitesimalStrain = (eulerianStretching F t : Mat3) := by
  simp [eulerianStretching_apply, coe_symPartSym3, velocityGradient_apply]

private lemma infRot_velGrad (F : ℝ → Mat3) (t : ℝ) :
    (deriv F t * (F t)⁻¹).infinitesimalRotation = (vorticity F t : Mat3) := by
  simp [vorticity_apply, coe_skewPartSkew3, velocityGradient_apply]

/-- Kinematic principal-stretch rate formula along a differentiable invertible motion `F`. -/
theorem deriv_principalStretch_along_spectral_motion {F Q : ℝ → Mat3} {w_curve : ℝ → Fin 3 → ℝ}
    {t : ℝ} (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0)
    (hQ : DifferentiableAt ℝ Q t)
    (hQ_orth : ∀ᶠ s in nhds t, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hw : ∀ k : Fin 3, DifferentiableAt ℝ (fun s ↦ w_curve s k) t)
    (hw_pos : ∀ k : Fin 3, 0 < w_curve t k)
    (hB_spec : ∀ᶠ s in nhds t,
      leftCauchyGreen (F s) = Q s * Matrix.diagonal (fun k ↦ w_curve s k ^ 2) * (Q s)ᵀ)
    (k : Fin 3) :
    deriv (fun s ↦ w_curve s k) t =
      w_curve t k * ((Q t)ᵀ * (eulerianStretching F t : Mat3) * Q t) k k ∧
    ((Q t)ᵀ * (eulerianStretching F t : Mat3) * Q t) k k =
      deriv (fun s ↦ w_curve s k) t / w_curve t k := by
  set Λ : ℝ → Mat3 := fun s ↦ Matrix.diagonal (fun j ↦ w_curve s j ^ 2)
  set Λ' : Mat3 := Matrix.diagonal (fun j ↦ 2 * w_curve t j * deriv (fun s ↦ w_curve s j) t)
  have hΛ_deriv : HasDerivAt Λ Λ' t := hasDerivAt_diagonal_mat3
    (fun s j ↦ w_curve s j ^ 2) (fun s j ↦ 2 * w_curve s j * deriv (fun r ↦ w_curve r j) s) t
    fun j ↦ hasDerivAt_sq_fn (hw j)
  obtain ⟨hB1, hB2⟩ := hasDerivAt_leftCauchyGreen hF.hasDerivAt hdet
  have hB_eq := hB2.symm.trans (hB1.unique
    (((hQ.hasDerivAt.mul hΛ_deriv).mul
      (hasDerivAt_mat3_transpose hQ.hasDerivAt)).congr_of_eventuallyEq
      (hB_spec.mono fun _ h ↦ h)))
  have hBt : leftCauchyGreen (F t) = Q t * Λ t * (Q t)ᵀ := hB_spec.self_of_nhds
  let Qt : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨Q t, hQ_orth.self_of_nhds⟩
  have hQTQ : (Q t)ᵀ * Q t = 1 := mem_orthogonalGroup_fin3_iff'.mp Qt.2
  set D := (eulerianStretching F t : Mat3)
  have hconj := congrFun (congrFun (congrArg (fun M ↦ (Q t)ᵀ * M * Q t) hB_eq) k) k
  have hlhs : ((Q t)ᵀ * ((deriv F t * (F t)⁻¹).infinitesimalStrain * leftCauchyGreen (F t) +
      leftCauchyGreen (F t) * (deriv F t * (F t)⁻¹).infinitesimalStrain +
      (deriv F t * (F t)⁻¹).infinitesimalRotation * leftCauchyGreen (F t) -
      leftCauchyGreen (F t) * (deriv F t * (F t)⁻¹).infinitesimalRotation) * Q t) k k =
      2 * w_curve t k ^ 2 * ((Q t)ᵀ * D * Q t) k k := by
    rw [infStrain_velGrad, infRot_velGrad, hBt]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
    have hR1 (X : Mat3) :
        (Q t)ᵀ * (Q t * Λ t * (Q t)ᵀ * X) * Q t = Λ t * ((Q t)ᵀ * X * Q t) := by
      simp only [← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
    have hL1 (X : Mat3) :
        (Q t)ᵀ * (X * (Q t * Λ t * (Q t)ᵀ)) * Q t = ((Q t)ᵀ * X * Q t) * Λ t := by
      simp only [Matrix.mul_assoc, hQTQ, Matrix.mul_one]
    rw [hL1, hR1, hL1, hR1]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Λ]
    ring
  have hskewQ : ((Q t)ᵀ * deriv Q t)ᵀ = -((Q t)ᵀ * deriv Q t) := by
    have h0 : deriv Q t * (Q t)ᵀ + Q t * (deriv Q t)ᵀ = 0 :=
      (hQ.hasDerivAt.mul (hasDerivAt_mat3_transpose hQ.hasDerivAt)).unique
        ((hasDerivAt_const t (1 : Mat3)).congr_of_eventuallyEq
          (hQ_orth.mono fun _ hs ↦ mem_orthogonalGroup_fin3_iff.mp hs))
    have hc := congrArg (fun M ↦ (Q t)ᵀ * M * Q t) h0
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
      show (Q t)ᵀ * (deriv Q t * (Q t)ᵀ) * Q t = (Q t)ᵀ * deriv Q t by
        simp only [Matrix.mul_assoc]; rw [hQTQ, Matrix.mul_one],
      show (Q t)ᵀ * (Q t * (deriv Q t)ᵀ) * Q t = ((Q t)ᵀ * deriv Q t)ᵀ by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, hQTQ,
          Matrix.one_mul]] at hc
    exact eq_neg_iff_add_eq_zero.mpr (by rwa [add_comm] at hc)
  have hrhs : ((Q t)ᵀ * ((deriv Q t * Λ t + Q t * Λ') * (Q t)ᵀ +
      (Q * Λ) t * (deriv Q t)ᵀ) * Q t) k k = 2 * w_curve t k * deriv (fun s ↦ w_curve s k) t := by
    have h1 : (Q t)ᵀ * ((deriv Q t * Λ t) * (Q t)ᵀ) * Q t = ((Q t)ᵀ * deriv Q t) * Λ t := by
      simp only [Matrix.mul_assoc]; rw [hQTQ, Matrix.mul_one]
    have h2 : (Q t)ᵀ * ((Q t * Λ') * (Q t)ᵀ) * Q t = Λ' := conj_transpose_restore Qt Λ'
    have h3 : (Q t)ᵀ * ((Q * Λ) t * (deriv Q t)ᵀ) * Q t = Λ t * ((Q t)ᵀ * deriv Q t)ᵀ := by
      rw [Pi.mul_apply, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul, Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.mul_add, h1, h2, h3, hskewQ,
      Matrix.mul_neg, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Λ, Λ', Matrix.diagonal_apply_eq]; ring
  have h12 : 2 * w_curve t k ^ 2 * ((Q t)ᵀ * D * Q t) k k =
      2 * w_curve t k * deriv (fun s ↦ w_curve s k) t := hlhs.symm.trans (hconj.trans hrhs)
  have hwk_ne : w_curve t k ≠ 0 := (hw_pos k).ne'
  have hd_eq : deriv (fun s ↦ w_curve s k) t = w_curve t k * ((Q t)ᵀ * D * Q t) k k :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hwk_ne) (by linarith)
  exact ⟨hd_eq, by rw [hd_eq, mul_div_cancel_left₀ _ hwk_ne]⟩

/-- Eigenprojection block stretch-rate identity `P_k(t) * D * P_k(t) = (μ̇_k / μ_k) • P_k(t)`. -/
theorem projector_mul_eulerianStretching_mul_projector {m : ℕ} {F : ℝ → Mat3}
    {P : Fin m → ℝ → Mat3} {μ : Fin m → ℝ → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0)
    (hP : ∀ l : Fin m, DifferentiableAt ℝ (P l) t)
    (hμ : ∀ l : Fin m, DifferentiableAt ℝ (μ l) t)
    (hproj : ∀ᶠ s in nhds t, ∀ i j : Fin m, P i s * P j s = if i = j then P i s else 0)
    (hB_spec : ∀ᶠ s in nhds t, leftCauchyGreen (F s) = ∑ l : Fin m, (μ l s ^ 2) • P l s)
    (k : Fin m) (hμk : μ k t ≠ 0) :
    P k t * (eulerianStretching F t : Mat3) * P k t = (deriv (μ k) t / μ k t) • P k t := by
  have hproj_t := hproj.self_of_nhds
  have hPkk : P k t * P k t = P k t := by simpa using hproj_t k k
  have hP_sand_zero (l : Fin m) : P k t * deriv (P l) t * P k t = 0 := by
    by_cases hlk : l = k
    · subst hlk
      have hd : deriv (P l) t * P l t + P l t * deriv (P l) t = deriv (P l) t :=
        ((hP l).hasDerivAt.mul (hP l).hasDerivAt).unique (((hP l).hasDerivAt).congr_of_eventuallyEq
          (hproj.mono fun s hs ↦ by simpa using hs l l))
      have hmul := congrArg (fun M ↦ P l t * M * P l t) hd
      rw [Matrix.mul_add, Matrix.add_mul,
        show P l t * (deriv (P l) t * P l t) * P l t = P l t * deriv (P l) t * P l t by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hPkk, ← Matrix.mul_assoc],
        show P l t * (P l t * deriv (P l) t) * P l t = P l t * deriv (P l) t * P l t by
          rw [← Matrix.mul_assoc (P l t), hPkk]] at hmul
      exact add_left_cancel (hmul.trans (add_zero _).symm)
    · have hd : deriv (P l) t * P k t + P l t * deriv (P k) t = 0 :=
        ((hP l).hasDerivAt.mul (hP k).hasDerivAt).unique
          ((hasDerivAt_const t (0 : Mat3)).congr_of_eventuallyEq
            (hproj.mono fun s hs ↦ by simpa [hlk] using hs l k))
      have hmul := congrArg (fun M ↦ P k t * M) hd
      have hPlk0 : P k t * P l t = 0 := by simpa [Ne.symm hlk] using hproj_t k l
      rwa [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPlk0,
        Matrix.zero_mul, add_zero] at hmul
  have hsum_deriv : HasDerivAt (fun s ↦ ∑ l : Fin m, (μ l s ^ 2) • P l s)
      (∑ l : Fin m, (μ l t ^ 2 • deriv (P l) t + (2 * μ l t * deriv (μ l) t) • P l t)) t := by
    have hsum_fun : (fun s ↦ ∑ l : Fin m, (μ l s ^ 2) • P l s) =
        ∑ l ∈ (Finset.univ : Finset (Fin m)), (fun s ↦ (μ l s ^ 2) • P l s) := by ext s r c; simp
    rw [hsum_fun]; exact HasDerivAt.sum fun l _ ↦ (hasDerivAt_sq_fn (hμ l)).smul (hP l).hasDerivAt
  obtain ⟨hB1, hB2⟩ := hasDerivAt_leftCauchyGreen hF.hasDerivAt hdet
  have hBeq := hB2.symm.trans ((hB1.congr_of_eventuallyEq
    (hB_spec.mono fun _ h ↦ h.symm)).unique hsum_deriv)
  have hBt := hB_spec.self_of_nhds
  have hBPk : leftCauchyGreen (F t) * P k t = (μ k t ^ 2) • P k t := by
    rw [hBt, Finset.sum_mul, Finset.sum_eq_single k (fun l _ hlk ↦ by
      rw [Matrix.smul_mul, show P l t * P k t = 0 by simpa [hlk] using hproj_t l k, smul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), Matrix.smul_mul, hPkk]
  have hPkB : P k t * leftCauchyGreen (F t) = (μ k t ^ 2) • P k t := by
    rw [hBt, Matrix.mul_sum, Finset.sum_eq_single k (fun l _ hlk ↦ by
      rw [Matrix.mul_smul, show P k t * P l t = 0 by simpa [Ne.symm hlk] using hproj_t k l,
        smul_zero]) (fun hk ↦ absurd (Finset.mem_univ k) hk), Matrix.mul_smul, hPkk]
  set D := (eulerianStretching F t : Mat3)
  have hlhs : P k t * ((deriv F t * (F t)⁻¹).infinitesimalStrain * leftCauchyGreen (F t) +
      leftCauchyGreen (F t) * (deriv F t * (F t)⁻¹).infinitesimalStrain +
      (deriv F t * (F t)⁻¹).infinitesimalRotation * leftCauchyGreen (F t) -
      leftCauchyGreen (F t) * (deriv F t * (F t)⁻¹).infinitesimalRotation) * P k t =
      (2 * μ k t ^ 2) • (P k t * D * P k t) := by
    rw [infStrain_velGrad, infRot_velGrad]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
    have hR (X : Mat3) : P k t * (X * leftCauchyGreen (F t)) * P k t =
        (μ k t ^ 2) • (P k t * X * P k t) := by
      rw [Matrix.mul_assoc (P k t) X, Matrix.mul_assoc (P k t) (X * _), Matrix.mul_assoc X, hBPk,
        Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc]
    have hL (X : Mat3) : P k t * (leftCauchyGreen (F t) * X) * P k t =
        (μ k t ^ 2) • (P k t * X * P k t) := by
      rw [← Matrix.mul_assoc (P k t) (leftCauchyGreen (F t)) X, hPkB, Matrix.smul_mul,
        Matrix.smul_mul]
    rw [hR D, hL D, hR _, hL _, add_sub_cancel_right, ← add_smul, two_mul]
  have hrhs : P k t * (∑ l : Fin m, (μ l t ^ 2 • deriv (P l) t +
      (2 * μ l t * deriv (μ l) t) • P l t)) * P k t = (2 * μ k t * deriv (μ k) t) • P k t := by
    rw [Matrix.mul_sum, Finset.sum_mul, Finset.sum_eq_single k (fun l _ hlk ↦ by
      have h0 : P k t * P l t = 0 := by simpa [Ne.symm hlk] using hproj_t k l
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hP_sand_zero l,
        smul_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, h0, Matrix.zero_mul, smul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, hP_sand_zero k, smul_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
      hPkk, hPkk]
  have hsand' := hlhs.symm.trans ((congrArg (fun M ↦ P k t * M * P k t) hBeq).trans hrhs)
  have h2ne : 2 * μ k t ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hμk)
  calc P k t * D * P k t
      = (2 * μ k t ^ 2)⁻¹ • ((2 * μ k t ^ 2) • (P k t * D * P k t)) := by
          rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    _ = (2 * μ k t ^ 2)⁻¹ • ((2 * μ k t * deriv (μ k) t) • P k t) := by rw [hsand']
    _ = (deriv (μ k) t / μ k t) • P k t := by rw [smul_smul]; congr 1; field_simp [hμk]

/-! ### Eigenprojection Material Spins and Three-Term Representation Bridge -/

/-- Scalar kernel admissibility predicate for Xiao–Bruhns–Meyers eigenprojection material spins:
antisymmetry `g y x = -g x y` and degree-`0` homogeneity `g (α * x) (α * y) = g x y` on
`(0, ∞)²`. -/
def IsEigenSpinKernel (g : ℝ → ℝ → ℝ) : Prop :=
  (∀ x > 0, ∀ y > 0, g y x = -g x y) ∧
    (∀ x > 0, ∀ y > 0, ∀ α > 0, g (α * x) (α * y) = g x y)
/-- Unfolding lemma for `IsEigenSpinKernel`. -/
theorem isEigenSpinKernel_def (g : ℝ → ℝ → ℝ) : IsEigenSpinKernel g =
    ((∀ x > 0, ∀ y > 0, g y x = -g x y) ∧
      (∀ x > 0, ∀ y > 0, ∀ α > 0, g (α * x) (α * y) = g x y)) := by rfl
/-- Characterization of `IsEigenSpinKernel g` via antisymmetry and degree-`0` homogeneity. -/
@[simp, grind =] theorem isEigenSpinKernel_iff (g : ℝ → ℝ → ℝ) : IsEigenSpinKernel g ↔
    (∀ x > 0, ∀ y > 0, g y x = -g x y) ∧
      (∀ x > 0, ∀ y > 0, ∀ α > 0, g (α * x) (α * y) = g x y) := by rfl
/-- Vanishing of `IsEigenSpinKernel g` along the positive diagonal `x = y > 0`. -/
theorem IsEigenSpinKernel.diag_zero {g : ℝ → ℝ → ℝ} (hg : IsEigenSpinKernel g) {x : ℝ}
    (hx : 0 < x) : g x x = 0 := by have h := hg.1 x hx x hx; linarith
/-- Single-ratio reduction `g x y = g (x / y) 1` on `(0, ∞)²`. -/
theorem IsEigenSpinKernel.eq_div_one {g : ℝ → ℝ → ℝ} (hg : IsEigenSpinKernel g) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : g x y = g (x / y) 1 := by
  have h := hg.2 (x / y) (div_pos hx hy) 1 zero_lt_one y hy
  rwa [mul_div_cancel₀ _ hy.ne', mul_one] at h

/-- Eigenprojection relative spin tensor `Υ̃(V, D) ∈ Skew3` generated by scalar kernel `g`. -/
noncomputable def eigenRelativeSpin (g : ℝ → ℝ → ℝ) (V D : Sym3) : Skew3 :=
  skewPartSkew3 (∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
    g (distinctEigenvalue V i) (distinctEigenvalue V j) •
      ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)))
/-- Unfolding lemma for `eigenRelativeSpin`. -/
theorem eigenRelativeSpin_def : eigenRelativeSpin = fun (g : ℝ → ℝ → ℝ) (V D : Sym3) ↦
    skewPartSkew3 (∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
      g (distinctEigenvalue V i) (distinctEigenvalue V j) •
        ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3))) := by rfl

/-- General expansion of `eigenRelativeSpin g V D` via the antisymmetrized kernel. -/
theorem coe_eigenRelativeSpin (g : ℝ → ℝ → ℝ) (V D : Sym3) :
    (eigenRelativeSpin g V D : Mat3) =
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
        ((1 / 2 : ℝ) * (g (distinctEigenvalue V i) (distinctEigenvalue V j) -
          g (distinctEigenvalue V j) (distinctEigenvalue V i))) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
  rw [eigenRelativeSpin_def, coe_skewPartSkew3, Matrix.infinitesimalRotation_def,
    Matrix.transpose_sum]
  simp_rw [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul,
    sym3_coe_transpose, Matrix.mul_assoc]
  rw [sum_univ_erase_swap (fun i j ↦ g (distinctEigenvalue V j) (distinctEigenvalue V i) •
    ((eigenProjection V i : Mat3) * ((D : Mat3) * (eigenProjection V j : Mat3)))),
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, smul_smul]

/-- On `V ∈ SymPosDef3`, whenever `g` is antisymmetric on `(0, ∞)²`, `eigenRelativeSpin g V D`
evaluates directly to `∑_{i ≠ j} g(λ_i, λ_j) • (V_i * D * V_j)`. -/
theorem coe_eigenRelativeSpin_of_antisymm {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {V : Sym3} (hV : V ∈ SymPosDef3) (D : Sym3) :
    (eigenRelativeSpin g V D : Mat3) =
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
        g (distinctEigenvalue V i) (distinctEigenvalue V j) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
  rw [coe_eigenRelativeSpin]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hg _ (distinctEigenvalue_pos_of_mem_symPosDef3 hV i)
    _ (distinctEigenvalue_pos_of_mem_symPosDef3 hV j)]
  congr 1; ring

/-- `ℝ`-linear map `D ↦ eigenRelativeSpin g V D` for fixed `g` and `V`. -/
noncomputable def eigenRelativeSpinLin (g : ℝ → ℝ → ℝ) (V : Sym3) : Sym3 →ₗ[ℝ] Skew3 where
  toFun D := eigenRelativeSpin g V D
  map_add' D₁ D₂ := Subtype.ext <| by
    rw [AddSubgroup.coe_add, coe_eigenRelativeSpin, coe_eigenRelativeSpin, coe_eigenRelativeSpin,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [AddSubgroup.coe_add, Matrix.mul_add, Matrix.add_mul, smul_add]
  map_smul' c D := Subtype.ext <| by
    rw [RingHom.id_apply, coe_smul_skew3, coe_eigenRelativeSpin, coe_eigenRelativeSpin,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [coe_smul_sym3, Matrix.mul_smul, Matrix.smul_mul, smul_comm]

/-- Entrywise principal-axes evaluation of an off-diagonal eigenprojection sum. -/
theorem conj_transpose_sum_offDiag_eigenProjection_apply {V : Sym3}
    {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {wv : Fin 3 → ℝ}
    (hV : (V : Mat3) = (Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ)
    (f : ℝ → ℝ → ℝ) (D : Sym3) (r c : Fin 3) :
    ((Q : Mat3)ᵀ *
      (∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
        f (distinctEigenvalue V i) (distinctEigenvalue V j) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3))) *
      (Q : Mat3)) r c =
      if wv r = wv c then 0
      else f (wv r) (wv c) * ((Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)) r c := by
  obtain ⟨ir, hir⟩ := exists_distinctEigenvalue_eq_of_mem
    (mem_distinctEigenvalueFinset_of_conj_diagonal hV r)
  obtain ⟨ic, hic⟩ := exists_distinctEigenvalue_eq_of_mem
    (mem_distinctEigenvalueFinset_of_conj_diagonal hV c)
  set d := (Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)
  have hterm (i j : Fin (eigenIndex V)) :
      ((Q : Mat3)ᵀ * ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) *
        (Q : Mat3)) r c = if i = ir ∧ j = ic then d r c else 0 := by
    have hsand : (Q : Mat3)ᵀ *
        ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) * (Q : Mat3) =
        ((Q : Mat3)ᵀ * (eigenProjection V i : Mat3) * (Q : Mat3)) * d *
          ((Q : Mat3)ᵀ * (eigenProjection V j : Mat3) * (Q : Mat3)) := by
      dsimp only [d]; rw [← conj_transpose_mat3_mul, ← conj_transpose_mat3_mul, Matrix.mul_assoc]
    rw [hsand, conj_transpose_eigenProjection_of_conj_diagonal hV i,
      conj_transpose_eigenProjection_of_conj_diagonal hV j,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hri : (wv r = distinctEigenvalue V i) ↔ i = ir := by
      rw [← hir]; exact ⟨fun h ↦ (injective_distinctEigenvalue V h).symm, fun h ↦ h ▸ rfl⟩
    have hcj : (wv c = distinctEigenvalue V j) ↔ j = ic := by
      rw [← hic]; exact ⟨fun h ↦ (injective_distinctEigenvalue V h).symm, fun h ↦ h ▸ rfl⟩
    simp only [hri, hcj]
    by_cases h1 : i = ir <;> by_cases h2 : j = ic <;> simp [h1, h2]
  simp_rw [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, hterm]
  by_cases hrc : wv r = wv c
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrc h]
    have hir_ic : ir = ic := injective_distinctEigenvalue V (hir.trans (hrc.trans hic.symm))
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    by_cases h1 : i = ir
    · subst h1; subst hir_ic; simp [hne]
    · simp [h1]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrc]
    have hir_ne : ic ≠ ir := fun h ↦ hrc (hir.symm.trans (h ▸ hic))
    rw [Finset.sum_eq_single ir
      (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun hmem ↦ absurd (Finset.mem_univ ir) hmem),
      Finset.sum_eq_single ic
      (fun j _ hj ↦ by simp [hj])
      (fun hmem ↦ absurd (Finset.mem_erase.mpr ⟨hir_ne, Finset.mem_univ ic⟩) hmem)]
    simp only [and_self, ↓reduceIte, hir, hic]

/-- Principal-axes entrywise evaluation of `eigenRelativeSpin g V D`. -/
theorem conj_transpose_eigenRelativeSpin_apply (g : ℝ → ℝ → ℝ) {V : Sym3}
    {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {wv : Fin 3 → ℝ}
    (hV : (V : Mat3) = (Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ) (D : Sym3) (r c : Fin 3) :
    ((Q : Mat3)ᵀ * (eigenRelativeSpin g V D : Mat3) * (Q : Mat3)) r c =
      if wv r = wv c then 0
      else (1 / 2 : ℝ) * (g (wv r) (wv c) - g (wv c) (wv r)) *
        ((Q : Mat3)ᵀ * (D : Mat3) * (Q : Mat3)) r c := by
  rw [coe_eigenRelativeSpin]
  exact conj_transpose_sum_offDiag_eigenProjection_apply hV
    (fun x y ↦ (1 / 2 : ℝ) * (g x y - g y x)) D r c

/-- Orthogonal equivariance
`eigenRelativeSpin g (Q V Qᵀ) (Q D Qᵀ) = Q * eigenRelativeSpin g V D * Qᵀ`. -/
theorem coe_eigenRelativeSpin_conjSym3 (g : ℝ → ℝ → ℝ) (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (V D : Sym3) :
    (eigenRelativeSpin g (conjSym3 (Q : Mat3) V) (conjSym3 (Q : Mat3) D) : Mat3) =
      (Q : Mat3) * (eigenRelativeSpin g V D : Mat3) * (Q : Mat3)ᵀ := by
  obtain ⟨U, hUmat⟩ := exists_orthogonal_coe_principalEigenvalues V
  have hQVmat : (conjSym3 (Q : Mat3) V : Mat3) =
      ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3) *
        Matrix.diagonal (principalEigenvalues V) *
        ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3)ᵀ := by
    rw [coe_conjSym3, hUmat, ← conj_orthogonal_mul]
  have hd_eq : ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3)ᵀ *
      (conjSym3 (Q : Mat3) D : Mat3) * ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3) =
      (U : Mat3)ᵀ * (D : Mat3) * (U : Mat3) := by
    rw [coe_conjSym3, Submonoid.coe_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q : Mat3)ᵀ (Q : Mat3), mem_orthogonalGroup_fin3_iff'.mp Q.2,
      Matrix.one_mul, ← Matrix.mul_assoc (Q : Mat3)ᵀ (Q : Mat3),
      mem_orthogonalGroup_fin3_iff'.mp Q.2, Matrix.one_mul]
  have hmat : ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3)ᵀ *
      (eigenRelativeSpin g (conjSym3 (Q : Mat3) V) (conjSym3 (Q : Mat3) D) : Mat3) *
      ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3) =
      (U : Mat3)ᵀ * (eigenRelativeSpin g V D : Mat3) * (U : Mat3) := by
    ext r c
    rw [conj_transpose_eigenRelativeSpin_apply g hQVmat,
      conj_transpose_eigenRelativeSpin_apply g hUmat, hd_eq]
  rw [← conj_restore U (eigenRelativeSpin g V D : Mat3), ← hmat, ← conj_orthogonal_mul,
    conj_restore (Q * U)]

/-- Every admissible scalar kernel `IsEigenSpinKernel g` induces a genuine Xiao–Bruhns–Meyers
material relative spin `(B, D) ↦ eigenRelativeSpin g (leftStretchOfSym3 B) D`. -/
theorem isMaterialRelativeSpin_eigenRelativeSpin {g : ℝ → ℝ → ℝ} (hg : IsEigenSpinKernel g) :
    IsMaterialRelativeSpin (fun B D ↦ eigenRelativeSpin g (leftStretchOfSym3 B) D) := by
  refine (isMaterialRelativeSpin_iff _).mpr ⟨(isIsotropicRelativeSpin_iff _).mpr
    fun Q B hB D ↦ ?_, fun B _ ↦ ⟨eigenRelativeSpinLin g (leftStretchOfSym3 B), fun _ ↦ rfl⟩,
    fun B hB α hα D ↦ ?_⟩
  · rw [leftStretchOfSym3_conjSym3 Q hB, coe_eigenRelativeSpin_conjSym3]
  · set V := leftStretchOfSym3 B
    have hV : V ∈ SymPosDef3 := (leftStretchOfSym3_mem_symPosDef3_iff B).mpr hB
    obtain ⟨U, hUmat⟩ := exists_orthogonal_coe_principalEigenvalues V
    have hUαmat : (leftStretchOfSym3 (α • B) : Mat3) =
        (U : Mat3) * Matrix.diagonal (fun k ↦ Real.sqrt α * principalEigenvalues V k) *
          (U : Mat3)ᵀ := by
      rw [leftStretchOfSym3_smul_of_pos hB hα, coe_smul_sym3, hUmat, smul_conj_diagonal]
    have hsqα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    apply skew3_ext_of_conj U
    ext r c
    rw [conj_transpose_eigenRelativeSpin_apply g hUαmat,
      conj_transpose_eigenRelativeSpin_apply g hUmat]
    have hpr := principalEigenvalues_pos_of_mem_symPosDef3 hV r
    have hpc := principalEigenvalues_pos_of_mem_symPosDef3 hV c
    by_cases hrc : principalEigenvalues V r = principalEigenvalues V c
    · have hrc' : Real.sqrt α * principalEigenvalues V r =
          Real.sqrt α * principalEigenvalues V c := by rw [hrc]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrc' h, ite_eq_left_iff.mpr fun h ↦ absurd hrc h]
    · have hrc' : Real.sqrt α * principalEigenvalues V r ≠
          Real.sqrt α * principalEigenvalues V c := fun h ↦ hrc (mul_left_cancel₀ hsqα.ne' h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrc',
        ite_eq_right_iff.mpr fun h ↦ absurd h hrc, hg.2 _ hpr _ hpc _ hsqα,
        hg.2 _ hpc _ hpr _ hsqα]

/-- Exact bridge between `materialRelativeSpin3 ν₁ ν₂ ν₃ B D` and `eigenRelativeSpin` on
`SymPosDef3`. -/
theorem materialRelativeSpin3_eq_eigenRelativeSpin (ν₁ ν₂ ν₃ : ℝ) {B : Sym3} (hB : B ∈ SymPosDef3)
    (D : Sym3) :
    materialRelativeSpin3 ν₁ ν₂ ν₃ B D =
      eigenRelativeSpin
        (fun x y ↦ (1 / 2 : ℝ) * (x ^ 2 - y ^ 2) *
          (ν₁ + ν₂ * (x ^ 2 + y ^ 2) + ν₃ * x ^ 2 * y ^ 2))
        (leftStretchOfSym3 B) D := by
  obtain ⟨U, hBU⟩ := exists_orthogonal_conj_principalEigenvalues B
  have hB_diag : (B : Mat3) =
      (U : Mat3) * Matrix.diagonal (fun k ↦ principalStretches B k ^ 2) * (U : Mat3)ᵀ := by
    simpa only [coe_conjSym3, coe_diagSym3, principalStretches_sq_of_mem_symPosDef3 hB] using
      congrArg Subtype.val hBU
  have hV_U : (leftStretchOfSym3 B : Mat3) =
      (U : Mat3) * Matrix.diagonal (principalStretches B) * (U : Mat3)ᵀ :=
    coe_leftStretchOfSym3_eq_conj_diagonal U (principalStretches_nonneg B) hB_diag
  set Dbar := conjSym3 (U : Mat3)ᵀ D
  have hUD : conjSym3 (U : Mat3) Dbar = D := Subtype.ext <| by
    dsimp only [Dbar]; rw [coe_conjSym3, coe_conjSym3, Matrix.transpose_transpose]
    exact conj_restore U (D : Mat3)
  have hLHS : (U : Mat3)ᵀ * (materialRelativeSpin3 ν₁ ν₂ ν₃ B D : Mat3) * (U : Mat3) =
      (materialRelativeSpin3 ν₁ ν₂ ν₃ (diagSym3 (principalEigenvalues B)) Dbar : Mat3) := by
    have hc := coe_materialRelativeSpin3_conjSym3 ν₁ ν₂ ν₃ U
      (diagSym3 (principalEigenvalues B)) Dbar
    rw [← hBU, hUD] at hc; rw [hc, conj_transpose_restore U]
  apply skew3_ext_of_conj U
  ext r c
  rw [hLHS, coe_materialRelativeSpin3_diagSym3_apply,
    conj_transpose_eigenRelativeSpin_apply _ hV_U]
  have hd_rc : (Dbar : Mat3) r c = ((U : Mat3)ᵀ * (D : Mat3) * (U : Mat3)) r c := by
    dsimp only [Dbar]; rw [coe_conjSym3, Matrix.transpose_transpose]
  rw [hd_rc, ← principalStretches_sq_of_mem_symPosDef3 hB r,
    ← principalStretches_sq_of_mem_symPosDef3 hB c]
  by_cases hrc : principalStretches B r = principalStretches B c
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrc h, hrc]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrc]; ring

/-! ### Explicit Corotational Rate of `B` and Stiffness Tensor `𝔸°(B)` -/

/-- Fourth-order corotational stiffness operator `𝔸°(B) : Sym3 →ₗ[ℝ] Sym3` associated with the
eigenprojection spin `eigenRelativeSpin g (leftStretchOfSym3 B) D`. -/
noncomputable def eigenStiffnessOp (g : ℝ → ℝ → ℝ) (B : Sym3) : Sym3 →ₗ[ℝ] Sym3 where
  toFun D := leftCauchyGreenStep B D 0 +
    mkSym3_commutator_skew B (eigenRelativeSpin g (leftStretchOfSym3 B) D)
  map_add' D₁ D₂ := Subtype.ext <| by
    have hlin : (eigenRelativeSpin g (leftStretchOfSym3 B) (D₁ + D₂) : Mat3) =
        (eigenRelativeSpin g (leftStretchOfSym3 B) D₁ : Mat3) +
          (eigenRelativeSpin g (leftStretchOfSym3 B) D₂ : Mat3) :=
      congrArg Subtype.val ((eigenRelativeSpinLin g (leftStretchOfSym3 B)).map_add D₁ D₂)
    simp only [AddSubgroup.coe_add, coe_leftCauchyGreenStep, coe_mkSym3_commutator_skew,
      AddSubgroup.coe_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero, hlin,
      Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c D := Subtype.ext <| by
    have hlin : (eigenRelativeSpin g (leftStretchOfSym3 B) (c • D) : Mat3) =
        c • (eigenRelativeSpin g (leftStretchOfSym3 B) D : Mat3) :=
      congrArg Subtype.val ((eigenRelativeSpinLin g (leftStretchOfSym3 B)).map_smul c D)
    rw [RingHom.id_apply, coe_smul_sym3]
    simp only [AddSubgroup.coe_add, coe_leftCauchyGreenStep, coe_mkSym3_commutator_skew,
      AddSubgroup.coe_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero,
      coe_smul_sym3, hlin, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

/-- Unfolding lemma for `eigenStiffnessOp`. -/
theorem eigenStiffnessOp_def (g : ℝ → ℝ → ℝ) (B D : Sym3) :
    eigenStiffnessOp g B D = leftCauchyGreenStep B D 0 +
      mkSym3_commutator_skew B (eigenRelativeSpin g (leftStretchOfSym3 B) D) := by rfl

/-- Commutator-spin expansion `B * D + D * B + (B * Υ̃ - Υ̃ * B)` of `eigenStiffnessOp g B D`. -/
@[simp, grind =] theorem coe_eigenStiffnessOp_apply (g : ℝ → ℝ → ℝ) (B D : Sym3) :
    (eigenStiffnessOp g B D : Mat3) =
      (B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3) +
        ((B : Mat3) * (eigenRelativeSpin g (leftStretchOfSym3 B) D : Mat3) -
          (eigenRelativeSpin g (leftStretchOfSym3 B) D : Mat3) * (B : Mat3)) := by
  rw [eigenStiffnessOp_def, AddSubgroup.coe_add, coe_leftCauchyGreenStep,
    coe_mkSym3_commutator_skew, AddSubgroup.coe_zero, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, sub_zero, add_comm ((D : Mat3) * (B : Mat3))]

private lemma commutator_offDiag_eigenProjection_sum {B : Sym3} (hB : B ∈ SymPosDef3)
    (f : ℝ → ℝ → ℝ) (D : Sym3) :
    let V := leftStretchOfSym3 B
    let S := ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
      f (distinctEigenvalue V i) (distinctEigenvalue V j) •
        ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3))
    (B : Mat3) * S - S * (B : Mat3) =
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
        (f (distinctEigenvalue V i) (distinctEigenvalue V j) *
          (distinctEigenvalue V i ^ 2 - distinctEigenvalue V j ^ 2)) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
  intro V S; dsimp only [S]
  rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_leftStretch_sandwich_proj hB (D : Mat3) i j,
    sandwich_proj_mul_leftStretch hB (D : Mat3) i j, smul_smul, smul_smul, ← sub_smul]
  congr 1; ring

/-- Eigenprojection expansion of `B * Υ̃(V, D) - Υ̃(V, D) * B` on `SymPosDef3`. -/
theorem commutator_eigenRelativeSpin_eq_sum {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    let V := leftStretchOfSym3 B
    (B : Mat3) * (eigenRelativeSpin g V D : Mat3) -
        (eigenRelativeSpin g V D : Mat3) * (B : Mat3) =
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
        (g (distinctEigenvalue V i) (distinctEigenvalue V j) *
          (distinctEigenvalue V i ^ 2 - distinctEigenvalue V j ^ 2)) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
  intro V
  rw [coe_eigenRelativeSpin_of_antisymm hg ((leftStretchOfSym3_mem_symPosDef3_iff B).mpr hB) D]
  exact commutator_offDiag_eigenProjection_sum hB g D

/-- Explicit eigenprojection representation of `eigenStiffnessOp g B D` on `SymPosDef3`. -/
theorem coe_eigenStiffnessOp_of_antisymm {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    let V := leftStretchOfSym3 B
    (eigenStiffnessOp g B D : Mat3) =
      (B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3) +
        ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
          (g (distinctEigenvalue V i) (distinctEigenvalue V j) *
            (distinctEigenvalue V i ^ 2 - distinctEigenvalue V j ^ 2)) •
            ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
  intro V; rw [coe_eigenStiffnessOp_apply, commutator_eigenRelativeSpin_eq_sum hg hB D]

/-- Trajectory corotational rate identity `D°/Dt[B] = 𝔸°(B).D` along any differentiable invertible
motion `F` with spin `Ω° = W + eigenRelativeSpin g V D`. -/
theorem corotationalRate_leftCauchyGreen_eigenSpin (gB : Sym3 → ℝ → ℝ → ℝ)
    {F : ℝ → Mat3} {t : ℝ} (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) :
    let B := fun s ↦ leftCauchyGreenSym3 (F s)
    let D := eulerianStretching F
    let Ω := fun s ↦ (vorticity F s : Mat3) +
      (eigenRelativeSpin (gB (B s)) (leftStretchOfSym3 (B s)) (D s) : Mat3)
    corotationalRate Ω (fun s ↦ leftCauchyGreen (F s)) t =
      (eigenStiffnessOp (gB (B t)) (B t) (D t) : Mat3) := by
  intro B D Ω
  have hzj := zarembaJaumannRate_leftCauchyGreen hF hdet
  rw [zarembaJaumannRate_apply] at hzj
  rw [corotationalRate_apply, coe_eigenStiffnessOp_apply]
  dsimp only [B, D, Ω]
  rw [coe_leftCauchyGreenSym3, vorticity_apply, coe_skewPartSkew3, Matrix.mul_add, Matrix.add_mul]
  calc _ = (deriv (fun s ↦ leftCauchyGreen (F s)) t +
          leftCauchyGreen (F t) * Matrix.infinitesimalRotation (velocityGradient F t) -
          Matrix.infinitesimalRotation (velocityGradient F t) * leftCauchyGreen (F t)) +
          (leftCauchyGreen (F t) * (eigenRelativeSpin (gB (leftCauchyGreenSym3 (F t)))
              (leftStretchOfSym3 (leftCauchyGreenSym3 (F t))) (eulerianStretching F t) : Mat3) -
            (eigenRelativeSpin (gB (leftCauchyGreenSym3 (F t)))
              (leftStretchOfSym3 (leftCauchyGreenSym3 (F t))) (eulerianStretching F t) : Mat3) *
              leftCauchyGreen (F t)) := by abel
    _ = _ := by rw [hzj]; abel

/-- Minor-symmetric extension of `eigenStiffnessOp g B` to a linear operator `Mat3 →ₗ[ℝ] Mat3`. -/
noncomputable def eigenStiffnessMatOp (g : ℝ → ℝ → ℝ) (B : Sym3) : Mat3 →ₗ[ℝ] Mat3 where
  toFun X := (eigenStiffnessOp g B (symPartCLM X) : Mat3)
  map_add' X Y := by rw [map_add, map_add, AddSubgroup.coe_add]
  map_smul' c X := by rw [map_smul, map_smul, RingHom.id_apply]; rfl
/-- Unfolding lemma for `eigenStiffnessMatOp`. -/
theorem eigenStiffnessMatOp_def (g : ℝ → ℝ → ℝ) (B : Sym3) (X : Mat3) :
    eigenStiffnessMatOp g B X = (eigenStiffnessOp g B (symPartCLM X) : Mat3) := by rfl
/-- Application of `eigenStiffnessMatOp g B` to `X : Mat3`. -/
@[simp, grind =] theorem eigenStiffnessMatOp_apply (g : ℝ → ℝ → ℝ) (B : Sym3) (X : Mat3) :
    eigenStiffnessMatOp g B X = (eigenStiffnessOp g B (symPartSym3 X) : Mat3) := by
  rw [eigenStiffnessMatOp_def, symPartCLM_apply]
/-- Restriction of `eigenStiffnessMatOp g B` to symmetric matrices `D : Sym3`. -/
@[grind =] theorem eigenStiffnessMatOp_coe_sym3 (g : ℝ → ℝ → ℝ) (B D : Sym3) :
    eigenStiffnessMatOp g B (D : Mat3) = (eigenStiffnessOp g B D : Mat3) := by
  rw [eigenStiffnessMatOp_apply, symPartSym3_coe]

/-- Symmetric-tensor-product representation of `𝔸°(B)` on `Mat3`. -/
theorem eigenStiffnessMatOp_eq_symTensorProd {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3) :
    let V := leftStretchOfSym3 B
    eigenStiffnessMatOp g B =
      symTensorProd (B : Mat3) 1 + symTensorProd 1 (B : Mat3) +
        ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
          (g (distinctEigenvalue V i) (distinctEigenvalue V j) *
            (distinctEigenvalue V i ^ 2 - distinctEigenvalue V j ^ 2)) •
            symTensorProd (eigenProjection V i : Mat3) (eigenProjection V j : Mat3) := by
  intro V; ext X r c
  rw [eigenStiffnessMatOp_apply, coe_eigenStiffnessOp_of_antisymm hg hB (symPartSym3 X)]
  dsimp only [V]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, symTensorProd_apply,
    coe_symPartSym3, Matrix.transpose_one, sym3_coe_transpose, Matrix.mul_one, Matrix.one_mul,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Minor symmetry `IsMinorSymmetric` of `eigenStiffnessMatOp g B`. -/
theorem isMinorSymmetric_eigenStiffnessMatOp (g : ℝ → ℝ → ℝ) (B : Sym3) :
    IsMinorSymmetric (eigenStiffnessMatOp g B) := by
  rw [isMinorSymmetric_iff_mapsTo_and_skew_eq_zero]
  refine ⟨fun S _ ↦ sym3_coe_isSymm _, fun Ω hΩ ↦ ?_⟩
  have hsym0 : symPartSym3 Ω = 0 := Subtype.ext <| by
    rw [coe_symPartSym3, AddSubgroup.coe_zero]
    exact Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hΩ
  rw [eigenStiffnessMatOp_apply, hsym0, map_zero, AddSubgroup.coe_zero]

/-- Major symmetry (Frobenius self-adjointness) of `eigenStiffnessOp g B` for all `g` and
`B ∈ SymPosDef3`. -/
theorem isMajorSymmetric_eigenStiffnessOp (g : ℝ → ℝ → ℝ) {B : Sym3} (hB : B ∈ SymPosDef3) :
    IsMajorSymmetric (eigenStiffnessOp g B) := by
  rw [isMajorSymmetric_iff]; intro D₁ D₂
  set V := leftStretchOfSym3 B
  set gAnti : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * (g x y - g y x)
  have hspin (D : Sym3) : (B : Mat3) * (eigenRelativeSpin g V D : Mat3) -
      (eigenRelativeSpin g V D : Mat3) * (B : Mat3) =
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
        (gAnti (distinctEigenvalue V i) (distinctEigenvalue V j) *
          (distinctEigenvalue V i ^ 2 - distinctEigenvalue V j ^ 2)) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
    rw [coe_eigenRelativeSpin]; exact commutator_offDiag_eigenProjection_sum hB gAnti D
  have hp0 : ⟪(B : Mat3) * (D₁ : Mat3) + (D₁ : Mat3) * (B : Mat3), (D₂ : Mat3)⟫_ℝ =
      ⟪(B : Mat3) * (D₂ : Mat3) + (D₂ : Mat3) * (B : Mat3), (D₁ : Mat3)⟫_ℝ := by
    simpa only [coe_materialStiffnessOp_zero] using
      (isMajorSymmetric_iff _).mp (isMajorSymmetric_materialStiffnessOp 0 0 0 B) D₁ D₂
  have hterm_sym (i j : Fin (eigenIndex V)) :
      ⟪(eigenProjection V i : Mat3) * (D₁ : Mat3) * (eigenProjection V j : Mat3), (D₂ : Mat3)⟫_ℝ =
        ⟪(eigenProjection V j : Mat3) * (D₂ : Mat3) * (eigenProjection V i : Mat3),
          (D₁ : Mat3)⟫_ℝ := by
    simp only [frobenius_inner_mat3_eq_trace_transpose_mul, Matrix.transpose_mul,
      sym3_coe_transpose]
    rw [Matrix.trace_mul_comm ((eigenProjection V j : Mat3) * _)]
    simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm (eigenProjection V i : Mat3)]
    simp only [Matrix.mul_assoc]
  have hp1 : ⟪(B : Mat3) * (eigenRelativeSpin g V D₁ : Mat3) -
      (eigenRelativeSpin g V D₁ : Mat3) * (B : Mat3), (D₂ : Mat3)⟫_ℝ =
      ⟪(B : Mat3) * (eigenRelativeSpin g V D₂ : Mat3) -
        (eigenRelativeSpin g V D₂ : Mat3) * (B : Mat3), (D₁ : Mat3)⟫_ℝ := by
    rw [hspin D₁, hspin D₂, sum_inner, sum_inner]
    simp_rw [sum_inner, frob_smul_left]
    rw [← sum_univ_erase_swap (fun i j ↦
      gAnti (distinctEigenvalue V i) (distinctEigenvalue V j) *
        (distinctEigenvalue V i ^ 2 - distinctEigenvalue V j ^ 2) *
        ⟪(eigenProjection V i : Mat3) * (D₂ : Mat3) * (eigenProjection V j : Mat3),
          (D₁ : Mat3)⟫_ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm_sym i j]; dsimp only [gAnti]; ring
  rw [coe_eigenStiffnessOp_apply, coe_eigenStiffnessOp_apply,
    inner_add_left (x := (B : Mat3) * (D₁ : Mat3) + (D₁ : Mat3) * (B : Mat3)),
    inner_add_left (x := (B : Mat3) * (D₂ : Mat3) + (D₂ : Mat3) * (B : Mat3)), hp0, hp1]

/-- Spectral off-diagonal stiffness weight `z_{ij} = x² + y² + g(x, y) (x² - y²)`. -/
def eigenZCoeff (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := x ^ 2 + y ^ 2 + g x y * (x ^ 2 - y ^ 2)
/-- Unfolding lemma for `eigenZCoeff`. -/
theorem eigenZCoeff_def (g : ℝ → ℝ → ℝ) :
    eigenZCoeff g = fun x y ↦ x ^ 2 + y ^ 2 + g x y * (x ^ 2 - y ^ 2) := by rfl
/-- Evaluation of `eigenZCoeff g x y`. -/
@[simp, grind =] theorem eigenZCoeff_apply (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    eigenZCoeff g x y = x ^ 2 + y ^ 2 + g x y * (x ^ 2 - y ^ 2) := by rfl
/-- Diagonal identity `eigenZCoeff g x x = 2 * x ^ 2`. -/
@[grind =] theorem eigenZCoeff_self (g : ℝ → ℝ → ℝ) (x : ℝ) :
    eigenZCoeff g x x = 2 * x ^ 2 := by rw [eigenZCoeff_apply]; ring
/-- Symmetry `eigenZCoeff g y x = eigenZCoeff g x y` for antisymmetric `g`. -/
theorem eigenZCoeff_symm {g : ℝ → ℝ → ℝ} {x y : ℝ} (hg : g y x = -g x y) :
    eigenZCoeff g y x = eigenZCoeff g x y := by rw [eigenZCoeff_apply, eigenZCoeff_apply, hg]; ring

/-- Eigenprojection decomposition of the anticommutator `B * D + D * B` on `SymPosDef3`. -/
theorem anticommutator_eq_coaxial_add_orthogonal {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    let V := leftStretchOfSym3 B
    (B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3) =
      (2 : ℝ) • ∑ i : Fin (eigenIndex V),
        (distinctEigenvalue V i ^ 2) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V i : Mat3)) +
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
        (distinctEigenvalue V i ^ 2 + distinctEigenvalue V j ^ 2) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
  intro V
  conv_lhs => rw [mat3_eq_sum_diag_add_sum_offDiag_eigenProjection V (D : Mat3)]
  dsimp only [V]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Finset.sum_mul,
    mul_leftStretch_sandwich_proj hB (D : Mat3), sandwich_proj_mul_leftStretch hB (D : Mat3)]
  rw [add_add_add_comm, ← two_smul ℝ, sum_erase_add]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (add_smul _ _ _).symm

/-- Coaxial-and-orthogonal `z_{ij}` decomposition of `eigenStiffnessOp g B D` on `SymPosDef3`. -/
theorem coe_eigenStiffnessOp_eq_coaxial_add_eigenZCoeff {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    let V := leftStretchOfSym3 B
    (eigenStiffnessOp g B D : Mat3) =
      (2 : ℝ) • ∑ i : Fin (eigenIndex V),
        (distinctEigenvalue V i ^ 2) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V i : Mat3)) +
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
        eigenZCoeff g (distinctEigenvalue V i) (distinctEigenvalue V j) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
  intro V
  rw [coe_eigenStiffnessOp_of_antisymm hg hB D, anticommutator_eq_coaxial_add_orthogonal hB D,
    add_assoc, sum_erase_add]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul, eigenZCoeff_apply]

/-- Kinematic stretch-rate form `2 ∑_i λ_i λ̇_i V_i + ∑_{i ≠ j} z_{ij} V_i D V_j` of
`eigenStiffnessOp g B D` whenever `V_i * D * V_i = (μ_dot i / λ_i) • V_i`. -/
theorem coe_eigenStiffnessOp_eq_stretchRate_add_eigenZCoeff {g : ℝ → ℝ → ℝ}
    (hg : ∀ x > 0, ∀ y > 0, g y x = -g x y) {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3)
    {μ_dot : Fin (eigenIndex (leftStretchOfSym3 B)) → ℝ}
    (hD_coax : ∀ i : Fin (eigenIndex (leftStretchOfSym3 B)),
      (eigenProjection (leftStretchOfSym3 B) i : Mat3) * (D : Mat3) *
        (eigenProjection (leftStretchOfSym3 B) i : Mat3) =
        (μ_dot i / distinctEigenvalue (leftStretchOfSym3 B) i) •
          (eigenProjection (leftStretchOfSym3 B) i : Mat3)) :
    let V := leftStretchOfSym3 B
    (eigenStiffnessOp g B D : Mat3) =
      (2 : ℝ) • ∑ i : Fin (eigenIndex V),
        (distinctEigenvalue V i * μ_dot i) • (eigenProjection V i : Mat3) +
      ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
        eigenZCoeff g (distinctEigenvalue V i) (distinctEigenvalue V j) •
          ((eigenProjection V i : Mat3) * (D : Mat3) * (eigenProjection V j : Mat3)) := by
  intro V
  have hV : V ∈ SymPosDef3 := (leftStretchOfSym3_mem_symPosDef3_iff B).mpr hB
  rw [coe_eigenStiffnessOp_eq_coaxial_add_eigenZCoeff hg hB D]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos := (distinctEigenvalue_pos_of_mem_symPosDef3 hV i).ne'
  rw [hD_coax i, smul_smul]; congr 1
  change distinctEigenvalue V i ^ 2 * (μ_dot i / distinctEigenvalue V i) =
    distinctEigenvalue V i * μ_dot i
  field_simp [hpos]


end Papers.arxiv_2409_19707
