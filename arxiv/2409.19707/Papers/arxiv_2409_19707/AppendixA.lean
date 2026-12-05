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

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Papers.arxiv_2409_19707.PrincipalEigenprojections
public import Papers.arxiv_2409_19707.StiffnessPositivity

import PaperLib.Analysis.Matrix.DissipativeExponential
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Appendix A Glossary, Material Calculus, and Hyperelastic Stress Identities

Formalization of the Appendix A algebraic notation, material-derivative calculus, curve-pushforward
interpretation, and hyperelastic stress identities (`pos_cor_1_2509.tex:1894–2057`) of
`arXiv:2409.19707v1` under standard Lean axioms (fourth-order minor/major symmetry and cyclic
Voigt conventions for `Sym_4(9)` and `Sym_4(6)` are formalized in `AppendixFourthOrder.lean`):

- Algebraic matrix groups `GL3`, `GLPos3`, trace-inner-product identity `tr(X) = ⟨X, I⟩`, cofactor
  matrix `Matrix.cofactor` and `Cof(X) = (det X) X⁻ᵀ`, deviatoric projection `Elasticity.deviatoric`
  and `deviatoricSym3`, and dyadic product `dyad3`.
- Material time derivative calculus along a motion `φ` (`\eqref{eqmat02}`–`\eqref{eqmat05}`),
  corotational back-rotation for general orthogonal and polar-rotation spin frames, and the tangent
  curve pushforward illustrated in Figure `yfig2` (`pos_cor_1_2509.tex:1940–2009`).
- Frobenius Riesz duals / tensor gradients `mat3Grad` (`Mat3 → ℝ`) and `sym3Grad` (`Sym3 → ℝ`),
  first and second Piola–Kirchhoff stresses (`firstPiolaStress`, `secondPiolaStress`), Cauchy
  stress `cauchyStress`, Kirchhoff stress `kirchhoffStress`, symmetry of `cauchyStress` under
  frame indifference, the Doyle–Ericksen formula (`S₂ = 2 D_C W̃`, `σ = (2 / J) F D_C W̃ Fᵀ`),
  the spatial `B` and left-stretch `V` stress formulas (`σ = (2 / J) D_B W̃(B) B = (1 / J)
  D_V W̃(V) V`), isotropic gradient commutation, the Richter formula (`τ = D_{log V} Ŵ(log V)`),
  and principal Cauchy/Kirchhoff stress eigenvalue diagonalizations and derivative identities
  (`σ_i`, `τ_i`).

## Source correspondence

- Appendix A (`pos_cor_1_2509.tex:1897–1982`): `trace_eq_frobenius_inner_one`, `GL3`, `GLPos3`,
  `cofactor_eq_det_smul_inv_transpose`, `deviatoric_fin3_eq`, `deviatoricSym3`,
  `materialTimeDeriv_spatialStress_eq_fderiv_leftCauchyGreen`,
  `corotationalRate_lagrangianStress_eq_backRotated`,
  `greenNaghdiRate_lagrangianStress_eq_backRotated`, `hasDerivAt_curve_pushforward_yfig2`.
- Appendix A (`pos_cor_1_2509.tex:2043–2056`): `mat3RieszDual`, `mat3Grad`, `sym3RieszDual`,
  `sym3Grad`, `firstPiolaStress`, `secondPiolaStress`, `cauchyStress`, `kirchhoffStress`,
  `firstPiolaStress_eq_cauchyStress_mul_cofactor`, `cauchyStress_isSymm_of_frameIndifferent`,
  `doyleEricksen_secondPiolaStress`, `doyleEricksen_cauchyStress`,
  `spatial_cauchyStress_of_leftCauchyGreen`, `spatial_kirchhoffStress_of_leftCauchyGreen`,
  `sym3Grad_comm_of_isIsotropicScalar`, `spatial_cauchyStress_of_leftStretch`,
  `richter_kirchhoffStress`, `richter_cauchyStress`, `principalKirchhoffStress_eq_deriv`,
  `principalCauchyStress_eq_deriv`.

## Formalization Notes

None (Section A.4 fourth-order positive-definiteness errata are formalized in
`AppendixFourthOrder.lean`).
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Helpers -/

private def mkSym3 (M : Mat3) (hM : Mᵀ = M) : Sym3 := ⟨M, mem_selfAdjoint_mat3_iff.mpr hM⟩
private lemma coe_smul_sym3 (r : ℝ) (S : Sym3) : ((r • S : Sym3) : Mat3) = r • (S : Mat3) := rfl
private lemma frob_smul_left (r : ℝ) (X Y : Mat3) : ⟪r • X, Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r X Y
private lemma frob_smul_right (r : ℝ) (X Y : Mat3) : ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frob_smul_left, real_inner_comm]

private def mat3Unit (i j : Fin 3) : Mat3 :=
  Matrix.of fun r c ↦ if r = i ∧ c = j then (1 : ℝ) else 0

private lemma mat3Unit_apply (i j r c : Fin 3) :
    mat3Unit i j r c = if r = i ∧ c = j then (1 : ℝ) else 0 := rfl

private lemma mat3Unit_transpose (i j : Fin 3) : (mat3Unit i j)ᵀ = mat3Unit j i := by
  ext r c; simp only [Matrix.transpose_apply, mat3Unit_apply, and_comm]

private lemma frobenius_inner_mat3Unit_left (i j : Fin 3) (H : Mat3) :
    ⟪mat3Unit i j, H⟫_ℝ = H i j := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, mat3Unit_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri; simp [hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro c _ hcj
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [hcj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma eq_sum_smul_mat3Unit (H : Mat3) :
    H = ∑ i : Fin 3, ∑ j : Fin 3, H i j • mat3Unit i j := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mat3Unit_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hjc; simp [Ne.symm hjc]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · intro i _ hir
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hir]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma frobenius_inner_transpose_left (X Y : Mat3) : ⟪Xᵀ, Y⟫_ℝ = ⟪X, Yᵀ⟫_ℝ := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, Matrix.transpose_transpose,
    frobenius_inner_mat3_eq_trace_mul_transpose, Matrix.transpose_transpose]

private lemma norm_transpose_mat3 (X : Mat3) : ‖Xᵀ‖ = ‖X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_inner_transpose_left, Matrix.transpose_transpose]

private lemma frobenius_inner_mul_right (A B C : Mat3) : ⟪A, B * C⟫_ℝ = ⟪Bᵀ * A, C⟫_ℝ := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, frobenius_inner_mat3_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma frobenius_inner_mul_left_right (A B C : Mat3) : ⟪A, B * C⟫_ℝ = ⟪A * Cᵀ, B⟫_ℝ := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, frobenius_inner_mat3_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc Aᵀ B C,
    Matrix.trace_mul_comm (Aᵀ * B) C, ← Matrix.mul_assoc]

private lemma frobenius_inner_symPartSym3_left (S : Sym3) (X : Mat3) :
    ⟪(S : Mat3), (symPartSym3 X : Mat3)⟫_ℝ = ⟪(S : Mat3), X⟫_ℝ := by
  rw [coe_symPartSym3, Matrix.infinitesimalStrain_def, frob_smul_right, inner_add_right,
    ← frobenius_inner_transpose_left (S : Mat3) X, sym3_coe_transpose]; ring

private lemma frobenius_inner_conj_transpose (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X Y : Mat3) :
    ⟪(Q : Mat3)ᵀ * X * (Q : Mat3), (Q : Mat3)ᵀ * Y * (Q : Mat3)⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, frobenius_inner_mat3_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (Q : Mat3)ᵀ, ← Matrix.mul_assoc (Q : Mat3),
    mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.one_mul,
    Matrix.mul_assoc Xᵀ (Y * (Q : Mat3)) (Q : Mat3)ᵀ, Matrix.mul_assoc Y (Q : Mat3) (Q : Mat3)ᵀ,
    mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.mul_one]

private lemma frobenius_inner_conj (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X Y : Mat3) :
    ⟪(Q : Mat3) * X * (Q : Mat3)ᵀ, (Q : Mat3) * Y * (Q : Mat3)ᵀ⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, frobenius_inner_mat3_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (Q : Mat3), ← Matrix.mul_assoc (Q : Mat3)ᵀ,
    mem_orthogonalGroup_fin3_iff'.mp Q.2, Matrix.one_mul,
    Matrix.mul_assoc Xᵀ (Y * (Q : Mat3)ᵀ) (Q : Mat3), Matrix.mul_assoc Y (Q : Mat3)ᵀ (Q : Mat3),
    mem_orthogonalGroup_fin3_iff'.mp Q.2, Matrix.mul_one]

private noncomputable def sym3SubtypeCLM : Sym3 →L[ℝ] Mat3 :=
  (selfAdjoint.submodule ℝ Mat3).subtypeL

private lemma isBoundedLinearMap_transpose :
    IsBoundedLinearMap ℝ (fun X : Mat3 ↦ Xᵀ) :=
  { map_add := Matrix.transpose_add
    map_smul := Matrix.transpose_smul
    bound := ⟨1, zero_lt_one, fun X ↦ by rw [one_mul, norm_transpose_mat3]⟩ }

private noncomputable def transposeCLM : Mat3 →L[ℝ] Mat3 :=
  isBoundedLinearMap_transpose.toContinuousLinearMap

private lemma isBoundedLinearMap_symPartSym3 :
    IsBoundedLinearMap ℝ symPartSym3 :=
  { map_add := fun X Y ↦ Subtype.ext <| by
      rw [coe_symPartSym3, AddSubgroup.coe_add, coe_symPartSym3, coe_symPartSym3,
        Matrix.infinitesimalStrain_add]
    map_smul := fun r X ↦ Subtype.ext <| by
      rw [coe_smul_sym3, coe_symPartSym3, coe_symPartSym3]
      ext i j; simp only [Matrix.smul_apply, Matrix.infinitesimalStrain_apply, smul_eq_mul]; ring
    bound := ⟨1, zero_lt_one, fun X ↦ by
      have hnorm : ‖symPartSym3 X‖ = ‖(symPartSym3 X : Mat3)‖ := rfl
      rw [one_mul, hnorm, coe_symPartSym3, Matrix.infinitesimalStrain_def, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * ‖X + Xᵀ‖
          ≤ (1 / 2 : ℝ) * (‖X‖ + ‖Xᵀ‖) := by gcongr; exact norm_add_le _ _
        _ = ‖X‖ := by rw [norm_transpose_mat3]; ring⟩ }

private noncomputable def symPartFrobCLM : Mat3 →L[ℝ] Sym3 :=
  isBoundedLinearMap_symPartSym3.toContinuousLinearMap

private lemma frobenius_norm_mul_le (A B : Mat3) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply]
  have hrow : ∀ i j : Fin 3, (∑ k : Fin 3, A i k * B k j) * (∑ k : Fin 3, A i k * B k j) ≤
      (∑ k : Fin 3, A i k * A i k) * (∑ k : Fin 3, B k j * B k j) := fun i j ↦ by
    simpa only [← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun k ↦ B k j)
  calc ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, A i k * B k j) * (∑ k : Fin 3, A i k * B k j)
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, A i k * A i k) * (∑ k : Fin 3, B k j * B k j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrow i j
    _ = (∑ i : Fin 3, ∑ k : Fin 3, A i k * A i k) *
          (∑ j : Fin 3, ∑ k : Fin 3, B k j * B k j) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin 3, ∑ k : Fin 3, A i k * A i k) *
          (∑ k : Fin 3, ∑ j : Fin 3, B k j * B k j) := by congr 1; exact Finset.sum_comm

private lemma isBoundedBilinearMap_mat3Mul :
    IsBoundedBilinearMap ℝ (fun p : Mat3 × Mat3 ↦ p.1 * p.2) :=
  { add_left := Matrix.add_mul
    smul_left := Matrix.smul_mul
    add_right := Matrix.mul_add
    smul_right := fun c x y ↦ Matrix.mul_smul x c y
    bound := ⟨1, zero_lt_one, fun A B ↦ by rw [one_mul]; exact frobenius_norm_mul_le A B⟩ }

private noncomputable def mulRightMat3CLM (A : Mat3) : Mat3 →L[ℝ] Mat3 :=
  IsBoundedLinearMap.toContinuousLinearMap (f := fun X : Mat3 ↦ X * A)
    { map_add := fun X Y ↦ Matrix.add_mul X Y A
      map_smul := fun c X ↦ Matrix.smul_mul c X A
      bound := ⟨‖A‖ + 1, by positivity, fun X ↦ (frobenius_norm_mul_le X A).trans <| by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg A]) (norm_nonneg X)⟩ }

private lemma hasDerivAt_sym3_iff {γ : ℝ → Sym3} {v : Sym3} {t : ℝ} :
    HasDerivAt γ v t ↔ HasDerivAt (fun s ↦ (γ s : Mat3)) (v : Mat3) t := by
  refine ⟨fun h ↦ (sym3SubtypeCLM.hasFDerivAt.comp_hasDerivAt t h :
      HasDerivAt (fun s ↦ (γ s : Mat3)) (v : Mat3) t), fun h ↦ ?_⟩
  have hcomp : HasDerivAt (fun s ↦ symPartCLM (γ s : Mat3)) (symPartCLM (v : Mat3)) t :=
    symPartCLM.hasFDerivAt.comp_hasDerivAt t h
  have hv : symPartCLM (v : Mat3) = v := by rw [symPartCLM_apply, symPartSym3_coe]
  have hfn : (fun s ↦ symPartCLM (γ s : Mat3)) = γ :=
    funext fun s ↦ by rw [symPartCLM_apply, symPartSym3_coe]
  rwa [hv, hfn] at hcomp

private lemma isBoundedLinearMap_conjDiag (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
    IsBoundedLinearMap ℝ (fun v : Fin 3 → ℝ ↦ conjSym3 (Q : Mat3) (diagSym3 v)) :=
  { map_add := fun u v ↦ Subtype.ext <| by
      have hadd : Matrix.diagonal (u + v) = Matrix.diagonal u + Matrix.diagonal v := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [coe_conjSym3, AddSubgroup.coe_add, coe_conjSym3, coe_conjSym3, coe_diagSym3,
        coe_diagSym3, coe_diagSym3, hadd, Matrix.mul_add, Matrix.add_mul]
    map_smul := fun c v ↦ Subtype.ext <| by
      have hsmul : Matrix.diagonal (c • v) = c • Matrix.diagonal v := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [coe_smul_sym3, coe_conjSym3, coe_conjSym3, coe_diagSym3,
        coe_diagSym3, hsmul, Matrix.mul_smul, Matrix.smul_mul]
    bound := ⟨3, by norm_num, fun v ↦ by
      have hnorm : ‖conjSym3 (Q : Mat3) (diagSym3 v)‖ =
          ‖(Q : Mat3) * Matrix.diagonal v * (Q : Mat3)ᵀ‖ := by
        change ‖(conjSym3 (Q : Mat3) (diagSym3 v) : Mat3)‖ = _
        rw [coe_conjSym3, coe_diagSym3]
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hnorm, ← real_inner_self_eq_norm_sq,
        frobenius_inner_conj, frobenius_inner_mat3_eq_trace_transpose_mul,
        Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
        Fin.sum_univ_three]
      have hle : ∀ i : Fin 3, (v i) ^ 2 ≤ ‖v‖ ^ 2 := fun i ↦ by
        have hi : |v i| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v i)
        rw [← sq_abs (v i)]
        exact sq_le_sq' (by linarith [abs_nonneg (v i), norm_nonneg v]) hi
      calc (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)
          = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by ring
        _ ≤ ‖v‖ ^ 2 + ‖v‖ ^ 2 + ‖v‖ ^ 2 := add_le_add (add_le_add (hle 0) (hle 1)) (hle 2)
        _ ≤ (3 * ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]⟩ }

private noncomputable def conjDiagCLM (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
    (Fin 3 → ℝ) →L[ℝ] Sym3 :=
  (isBoundedLinearMap_conjDiag Q).toContinuousLinearMap

private lemma coe_conjDiagCLM (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    (conjDiagCLM Q v : Mat3) = (Q : Mat3) * Matrix.diagonal v * (Q : Mat3)ᵀ := by
  change (conjSym3 (Q : Mat3) (diagSym3 v) : Mat3) = _
  rw [coe_conjSym3, coe_diagSym3]

private lemma hasDerivAt_exp_smul_mat3_zero (A : Mat3) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) A 0 := by
  let toMat : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →L[ℝ] Mat3 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ Matrix.toEuclideanLin.symm L.toLinearMap
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
  have htoMat_inv : ∀ M : Mat3, toMat (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M) = M :=
    fun M ↦ LinearEquiv.symm_apply_apply Matrix.toEuclideanLin M
  have hclm := hasDerivAt_exp_smul_const (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) (0 : ℝ)
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ toMat (NormedSpace.exp (s • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A)))
      (toMat (NormedSpace.exp ((0 : ℝ) • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) *
        Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A)) 0 :=
    toMat.hasFDerivAt.comp_hasDerivAt 0 hclm
  have hfn : (fun s : ℝ ↦
      toMat (NormedSpace.exp (s • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A))) =
      fun s : ℝ ↦ NormedSpace.exp (s • A) := funext fun s ↦ by
    rw [← Matrix.toEuclideanCLM_exp_smul, htoMat_inv]
  have hval : toMat (NormedSpace.exp ((0 : ℝ) • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) *
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) = A := by
    rw [zero_smul, NormedSpace.exp_zero, one_mul, htoMat_inv]
  rwa [hfn, hval] at hcomp

private lemma hasDerivAt_conjSym3_exp_skew_zero (Ω : Skew3) (B : Sym3) :
    HasDerivAt (fun s : ℝ ↦ conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) B)
      (symPartSym3 ((Ω : Mat3) * (B : Mat3) - (B : Mat3) * (Ω : Mat3))) 0 := by
  rw [hasDerivAt_sym3_iff]
  have hsymm : ((Ω : Mat3) * (B : Mat3) - (B : Mat3) * (Ω : Mat3)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      sym3_coe_transpose, skew3_coe_transpose, Matrix.mul_neg, Matrix.neg_mul]; abel
  rw [coe_symPartSym3, Matrix.infinitesimalStrain_eq_self_of_isSymm hsymm]
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (Ω : Mat3))) (Ω : Mat3) 0 :=
    hasDerivAt_exp_smul_mat3_zero (Ω : Mat3)
  have hexpT : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • (Ω : Mat3)))ᵀ) (-(Ω : Mat3)) 0 := by
    simpa only [skew3_coe_transpose] using hasDerivAt_mat3_transpose hexp
  have hprod : HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp (s • (Ω : Mat3)) * (B : Mat3) *
        (NormedSpace.exp (s • (Ω : Mat3)))ᵀ)
      (((Ω : Mat3) * (B : Mat3)) * (NormedSpace.exp ((0 : ℝ) • (Ω : Mat3)))ᵀ +
        (NormedSpace.exp ((0 : ℝ) • (Ω : Mat3)) * (B : Mat3)) * (-(Ω : Mat3))) 0 :=
    ((hexp.mul_const (B : Mat3) :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (Ω : Mat3)) * (B : Mat3)) _ 0).mul hexpT)
  simpa only [coe_conjSym3, zero_smul, NormedSpace.exp_zero, Matrix.transpose_one, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, ← sub_eq_add_neg] using hprod

/-! ### Appendix A Algebraic Sets, Trace, Cofactor, and Deviatoric Projection -/

/-- Trace expressed via the Frobenius inner product with the identity matrix (`L1897`). -/
theorem trace_eq_frobenius_inner_one (X : Mat3) : X.trace = ⟪X, (1 : Mat3)⟫_ℝ :=
  (frobenius_inner_mat3_one_right X).symm

/-- General linear group `GL(3) = {X ∈ Mat3 | det X ≠ 0}` (`L1902`). -/
def GL3 : Set Mat3 := {X : Mat3 | X.det ≠ 0}
theorem gl3_def : GL3 = {X : Mat3 | X.det ≠ 0} := by rfl
@[simp, grind =] theorem mem_gl3_iff (X : Mat3) : X ∈ GL3 ↔ X.det ≠ 0 := by rfl

/-- Orientation-preserving general linear group `GL⁺(3) = {X ∈ Mat3 | 0 < det X}` (`L1903`). -/
def GLPos3 : Set Mat3 := {X : Mat3 | 0 < X.det}
theorem glPos3_def : GLPos3 = {X : Mat3 | 0 < X.det} := by rfl
@[simp, grind =] theorem mem_glPos3_iff (X : Mat3) : X ∈ GLPos3 ↔ 0 < X.det := by rfl
theorem glPos3_subset_gl3 : GLPos3 ⊆ GL3 := fun _ hX ↦ hX.ne'

/-- Explicit inverse-transpose cofactor identity `Cof(X) = (det X) X⁻ᵀ` on `GL3` (`L2044`). -/
theorem cofactor_eq_det_smul_inv_transpose {X : Mat3} (hX : X ∈ GL3) :
    X.cofactor = X.det • X⁻¹ᵀ := by
  have hXu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have hT : X.cofactorᵀ = X.det • X⁻¹ := calc
    X.cofactorᵀ = (X⁻¹ * X) * X.cofactorᵀ := by rw [Matrix.nonsing_inv_mul _ hXu, Matrix.one_mul]
    _ = X⁻¹ * (X * X.cofactorᵀ) := Matrix.mul_assoc _ _ _
    _ = X⁻¹ * (X.det • (1 : Mat3)) := by rw [Matrix.mul_cofactor_transpose]
    _ = X.det • X⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  calc X.cofactor = X.cofactorᵀᵀ := (Matrix.transpose_transpose _).symm
    _ = X.det • X⁻¹ᵀ := by rw [hT, Matrix.transpose_smul]

theorem cofactor_eq_det_smul_inv_transpose_of_mem_glPos3 {X : Mat3} (hX : X ∈ GLPos3) :
    X.cofactor = X.det • X⁻¹ᵀ := cofactor_eq_det_smul_inv_transpose (glPos3_subset_gl3 hX)

/-- Three-dimensional specialization of `Elasticity.deviatoric` (`L2045`). -/
theorem deviatoric_fin3_eq (X : Mat3) :
    Elasticity.deviatoric X = X - (1 / 3 : ℝ) • X.trace • (1 : Mat3) := by
  rw [Elasticity.deviatoric_def, Fintype.card_fin]; norm_num

/-- Deviatoric part `dev X = X - (1 / 3) tr(X) I` packaged in `Sym3`. -/
noncomputable def deviatoricSym3 (X : Sym3) : Sym3 :=
  ⟨Elasticity.deviatoric (X : Mat3),
    mem_selfAdjoint_mat3_iff.mpr (Elasticity.isSymm_deviatoric (sym3_coe_isSymm X))⟩
theorem deviatoricSym3_def : deviatoricSym3 = fun X ↦
    ⟨Elasticity.deviatoric (X : Mat3),
      mem_selfAdjoint_mat3_iff.mpr (Elasticity.isSymm_deviatoric (sym3_coe_isSymm X))⟩ := by rfl
@[simp, grind =] theorem coe_deviatoricSym3 (X : Sym3) :
    (deviatoricSym3 X : Mat3) = Elasticity.deviatoric (X : Mat3) := by rfl
theorem trace_deviatoricSym3 (X : Sym3) : (deviatoricSym3 X : Mat3).trace = 0 :=
  Elasticity.trace_deviatoric (X : Mat3)
theorem frobenius_inner_sym3One_deviatoricSym3 (X : Sym3) :
    ⟪(sym3One : Mat3), (deviatoricSym3 X : Mat3)⟫_ℝ = 0 := by
  rw [coe_sym3One, coe_deviatoricSym3]; exact Elasticity.frobenius_inner_one_deviatoric (X : Mat3)

/-! ### Tensor Gradients and Hyperelastic Stress Identities (`L2047–2056`) -/

/-- Frobenius Riesz dual of a linear functional `L : Mat3 →ₗ[ℝ] ℝ`. -/
def mat3RieszDual (L : Mat3 →ₗ[ℝ] ℝ) : Mat3 :=
  Matrix.of fun i j ↦ L (Matrix.of fun r c ↦ if r = i ∧ c = j then (1 : ℝ) else 0)
theorem mat3RieszDual_def (L : Mat3 →ₗ[ℝ] ℝ) : mat3RieszDual L =
    Matrix.of fun i j ↦ L (Matrix.of fun r c ↦ if r = i ∧ c = j then (1 : ℝ) else 0) := by rfl
@[simp, grind =] theorem mat3RieszDual_apply (L : Mat3 →ₗ[ℝ] ℝ) (i j : Fin 3) :
    mat3RieszDual L i j =
      L (Matrix.of fun r c ↦ if r = i ∧ c = j then (1 : ℝ) else 0) := by rfl

theorem frobenius_inner_mat3RieszDual (L : Mat3 →ₗ[ℝ] ℝ) (H : Mat3) :
    ⟪mat3RieszDual L, H⟫_ℝ = L H := by
  have h1 : ⟪mat3RieszDual L, H⟫_ℝ = ∑ i : Fin 3, ∑ j : Fin 3, H i j * L (mat3Unit i j) := by
    conv_lhs => rw [eq_sum_smul_mat3Unit H]
    rw [inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [frob_smul_right, real_inner_comm, frobenius_inner_mat3Unit_left, mat3RieszDual_apply]; rfl
  have h2 : L H = ∑ i : Fin 3, ∑ j : Fin 3, H i j * L (mat3Unit i j) := by
    conv_lhs => rw [eq_sum_smul_mat3Unit H]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  exact h1.trans h2.symm

theorem mat3RieszDual_unique {L : Mat3 →ₗ[ℝ] ℝ} {G : Mat3} (h : ∀ H : Mat3, ⟪G, H⟫_ℝ = L H) :
    G = mat3RieszDual L := sub_eq_zero.mp <| inner_self_eq_zero.mp (by
  rw [inner_sub_left, h, frobenius_inner_mat3RieszDual, sub_self] :
  ⟪G - mat3RieszDual L, G - mat3RieszDual L⟫_ℝ = 0)

/-- Tensor gradient `D_F W(F) ∈ Mat3` representing `fderiv ℝ W F` via Frobenius inner product. -/
noncomputable def mat3Grad (W : Mat3 → ℝ) (F : Mat3) : Mat3 :=
  mat3RieszDual (fderiv ℝ W F).toLinearMap
theorem mat3Grad_def (W : Mat3 → ℝ) (F : Mat3) :
    mat3Grad W F = mat3RieszDual (fderiv ℝ W F).toLinearMap := by rfl
@[grind =] theorem frobenius_inner_mat3Grad (W : Mat3 → ℝ) (F H : Mat3) :
    ⟪mat3Grad W F, H⟫_ℝ = fderiv ℝ W F H :=
  frobenius_inner_mat3RieszDual (fderiv ℝ W F).toLinearMap H

theorem mat3Grad_unique {W : Mat3 → ℝ} {F G : Mat3} (h : ∀ H : Mat3, fderiv ℝ W F H = ⟪G, H⟫_ℝ) :
    mat3Grad W F = G :=
  (mat3RieszDual_unique fun H ↦ (h H).symm).symm

/-- Symmetric Frobenius Riesz dual of a linear functional `L : Sym3 →ₗ[ℝ] ℝ`. -/
noncomputable def sym3RieszDual (L : Sym3 →ₗ[ℝ] ℝ) : Sym3 :=
  symPartSym3 (mat3RieszDual (L.comp symPartCLM.toLinearMap))
theorem sym3RieszDual_def (L : Sym3 →ₗ[ℝ] ℝ) :
    sym3RieszDual L = symPartSym3 (mat3RieszDual (L.comp symPartCLM.toLinearMap)) := by rfl

private lemma isSymm_mat3RieszDual_symPart (L : Sym3 →ₗ[ℝ] ℝ) :
    (mat3RieszDual (L.comp symPartCLM.toLinearMap)).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, mat3RieszDual_apply, mat3RieszDual_apply, LinearMap.comp_apply,
    LinearMap.comp_apply]
  have hsym : symPartCLM.toLinearMap (mat3Unit j i) = symPartCLM.toLinearMap (mat3Unit i j) := by
    apply Subtype.ext
    simp only [ContinuousLinearMap.coe_coe, symPartCLM_apply, coe_symPartSym3,
      Matrix.infinitesimalStrain_def, mat3Unit_transpose, add_comm]
  exact congrArg L hsym

@[simp, grind =] theorem coe_sym3RieszDual (L : Sym3 →ₗ[ℝ] ℝ) :
    (sym3RieszDual L : Mat3) = mat3RieszDual (L.comp symPartCLM.toLinearMap) := by
  rw [sym3RieszDual_def, coe_symPartSym3]
  exact Matrix.infinitesimalStrain_eq_self_of_isSymm (isSymm_mat3RieszDual_symPart L)

theorem frobenius_inner_sym3RieszDual (L : Sym3 →ₗ[ℝ] ℝ) (H : Sym3) :
    ⟪(sym3RieszDual L : Mat3), (H : Mat3)⟫_ℝ = L H := by
  rw [coe_sym3RieszDual, frobenius_inner_mat3RieszDual, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, symPartCLM_apply, symPartSym3_coe]

theorem sym3RieszDual_unique {L : Sym3 →ₗ[ℝ] ℝ} {G : Sym3}
    (h : ∀ H : Sym3, ⟪(G : Mat3), (H : Mat3)⟫_ℝ = L H) :
    G = sym3RieszDual L := by
  apply Subtype.ext; refine sub_eq_zero.mp ?_
  have h0 : ⟪(G : Mat3) - (sym3RieszDual L : Mat3),
      (G : Mat3) - (sym3RieszDual L : Mat3)⟫_ℝ = 0 := by
    rw [inner_sub_left, ← AddSubgroup.coe_sub, h, frobenius_inner_sym3RieszDual, sub_self]
  exact inner_self_eq_zero.mp h0

/-- Symmetric tensor gradient `D_B W̃(B) ∈ Sym3` representing `fderiv ℝ W̃ B` on `Sym3`. -/
noncomputable def sym3Grad (W : Sym3 → ℝ) (B : Sym3) : Sym3 :=
  sym3RieszDual (fderiv ℝ W B).toLinearMap
theorem sym3Grad_def (W : Sym3 → ℝ) (B : Sym3) :
    sym3Grad W B = sym3RieszDual (fderiv ℝ W B).toLinearMap := by rfl
@[grind =] theorem frobenius_inner_sym3Grad (W : Sym3 → ℝ) (B H : Sym3) :
    ⟪(sym3Grad W B : Mat3), (H : Mat3)⟫_ℝ = fderiv ℝ W B H :=
  frobenius_inner_sym3RieszDual (fderiv ℝ W B).toLinearMap H

theorem sym3Grad_unique {W : Sym3 → ℝ} {B G : Sym3}
    (h : ∀ H : Sym3, fderiv ℝ W B H = ⟪(G : Mat3), (H : Mat3)⟫_ℝ) :
    sym3Grad W B = G :=
  (sym3RieszDual_unique fun H ↦ (h H).symm).symm

/-- Non-symmetric first Piola–Kirchhoff stress tensor `S₁ = D_F W(F)` (`L2047`). -/
noncomputable def firstPiolaStress (W : Mat3 → ℝ) (F : Mat3) : Mat3 := mat3Grad W F
theorem firstPiolaStress_def (W : Mat3 → ℝ) (F : Mat3) :
    firstPiolaStress W F = mat3Grad W F := by rfl

/-- Symmetric second Piola–Kirchhoff stress tensor `S₂ = F⁻¹ S₁` (`L2048`). -/
noncomputable def secondPiolaStress (W : Mat3 → ℝ) (F : Mat3) : Mat3 := F⁻¹ * firstPiolaStress W F
theorem secondPiolaStress_def (W : Mat3 → ℝ) (F : Mat3) :
    secondPiolaStress W F = F⁻¹ * firstPiolaStress W F := by rfl

/-- Spatial Cauchy stress tensor `σ = (1 / det F) S₁ Fᵀ` (`L2049`). -/
noncomputable def cauchyStress (W : Mat3 → ℝ) (F : Mat3) : Mat3 :=
  (F.det)⁻¹ • (firstPiolaStress W F * Fᵀ)
theorem cauchyStress_def (W : Mat3 → ℝ) (F : Mat3) :
    cauchyStress W F = (F.det)⁻¹ • (firstPiolaStress W F * Fᵀ) := by rfl

/-- Spatial Kirchhoff stress tensor `τ = (det F) σ = S₁ Fᵀ` (`L2052`). -/
noncomputable def kirchhoffStress (W : Mat3 → ℝ) (F : Mat3) : Mat3 := F.det • cauchyStress W F
theorem kirchhoffStress_def (W : Mat3 → ℝ) (F : Mat3) :
    kirchhoffStress W F = F.det • cauchyStress W F := by rfl

theorem kirchhoffStress_eq_firstPiolaStress_mul_transpose (W : Mat3 → ℝ) {F : Mat3}
    (hF : F ∈ GL3) : kirchhoffStress W F = firstPiolaStress W F * Fᵀ := by
  rw [kirchhoffStress_def, cauchyStress_def, smul_smul, mul_inv_cancel₀ hF, one_smul]

theorem firstPiolaStress_eq_cauchyStress_mul_cofactor (W : Mat3 → ℝ) {F : Mat3} (hF : F ∈ GL3) :
    firstPiolaStress W F = cauchyStress W F * F.cofactor := by
  have hFu : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  rw [cauchyStress_def, cofactor_eq_det_smul_inv_transpose hF, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ hF, one_smul, Matrix.mul_assoc, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ hFu, Matrix.transpose_one, Matrix.mul_one]

theorem cauchyStress_eq_conj_secondPiolaStress (W : Mat3 → ℝ) {F : Mat3} (hF : F ∈ GL3) :
    cauchyStress W F = (F.det)⁻¹ • (F * secondPiolaStress W F * Fᵀ) := by
  have hFu : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  rw [secondPiolaStress_def, cauchyStress_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hFu, Matrix.one_mul]

/-- Objectivity (left `SO(3)` invariance) implies symmetry of the Cauchy stress tensor. -/
theorem cauchyStress_isSymm_of_frameIndifferent (W : Mat3 → ℝ) {F : Mat3}
    (hF_diff : DifferentiableAt ℝ W F)
    (hobj : ∀ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ, W ((Q : Mat3) * F) = W F) :
    (cauchyStress W F).IsSymm := by
  rw [cauchyStress_def, Matrix.IsSymm, Matrix.transpose_smul]
  congr 1
  have hskew_orth : ∀ Ω : Skew3, ⟪firstPiolaStress W F * Fᵀ, (Ω : Mat3)⟫_ℝ = 0 := by
    intro Ω
    have hexp : ∀ s : ℝ, NormedSpace.exp (s • (Ω : Mat3)) ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun s ↦ by
      have horth := exp_smul_skew3_mem_orthogonalGroup Ω s
      refine ⟨horth, ?_⟩
      have hdet_sq : (NormedSpace.exp (s • (Ω : Mat3))).det *
          (NormedSpace.exp (s • (Ω : Mat3))).det = 1 := by
        simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
          congrArg Matrix.det (mem_orthogonalGroup_fin3_iff.mp horth)
      have hsq : NormedSpace.exp (s • (Ω : Mat3)) =
          NormedSpace.exp ((s / 2) • (Ω : Mat3)) *
            NormedSpace.exp ((s / 2) • (Ω : Mat3)) := by
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
      have hnonneg : 0 ≤ (NormedSpace.exp (s • (Ω : Mat3))).det := by
        rw [hsq, Matrix.det_mul]; exact mul_self_nonneg _
      rcases mul_self_eq_one_iff.mp hdet_sq with h1 | hm1
      · exact h1
      · linarith
    have hconst : (fun s : ℝ ↦ W (NormedSpace.exp (s • (Ω : Mat3)) * F)) = fun _ ↦ W F :=
      funext fun s ↦ hobj ⟨NormedSpace.exp (s • (Ω : Mat3)), hexp s⟩
    have hd_zero : HasDerivAt (fun s : ℝ ↦ W (NormedSpace.exp (s • (Ω : Mat3)) * F)) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 (W F)
    have hcurve : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (Ω : Mat3)) * F)
        ((Ω : Mat3) * F) 0 :=
      (mulRightMat3CLM F).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_mat3_zero (Ω : Mat3))
    have hF_eq : NormedSpace.exp ((0 : ℝ) • (Ω : Mat3)) * F = F := by simp
    have hd_chain : HasDerivAt (fun s : ℝ ↦ W (NormedSpace.exp (s • (Ω : Mat3)) * F))
        (fderiv ℝ W F ((Ω : Mat3) * F)) 0 := by
      have hW_at : HasFDerivAt W (fderiv ℝ W F) (NormedSpace.exp ((0 : ℝ) • (Ω : Mat3)) * F) := by
        rw [hF_eq]; exact hF_diff.hasFDerivAt
      exact hW_at.comp_hasDerivAt 0 hcurve
    have heq : fderiv ℝ W F ((Ω : Mat3) * F) = 0 := hd_chain.unique hd_zero
    rw [firstPiolaStress_def, ← frobenius_inner_mul_left_right, frobenius_inner_mat3Grad]
    exact heq
  set M : Mat3 := firstPiolaStress W F * Fᵀ
  set K : Skew3 := skewPartSkew3 M
  have hK0 : ⟪M, (K : Mat3)⟫_ℝ = 0 := hskew_orth K
  have hKnorm : ⟪(K : Mat3), (K : Mat3)⟫_ℝ = 0 := by
    have hsym : ⟪(symPartSym3 M : Mat3), (K : Mat3)⟫_ℝ = 0 := by
      have h1 : ⟪Matrix.infinitesimalStrain M, (K : Mat3)⟫_ℝ =
          ⟪Matrix.infinitesimalStrain M, -(K : Mat3)⟫_ℝ := by
        conv_lhs =>
          rw [← (Matrix.isSymm_infinitesimalStrain M).eq, frobenius_inner_transpose_left,
            skew3_coe_transpose]
      rw [inner_neg_right] at h1
      rw [coe_symPartSym3]; linarith
    calc ⟪(K : Mat3), (K : Mat3)⟫_ℝ
        = ⟪(symPartSym3 M : Mat3) + (K : Mat3), (K : Mat3)⟫_ℝ := by
            rw [inner_add_left, hsym, zero_add]
      _ = ⟪M, (K : Mat3)⟫_ℝ := by rw [← eq_coe_symPartSym3_add_coe_skewPartSkew3 M]
      _ = 0 := hK0
  have hKeq : (K : Mat3) = 0 := inner_self_eq_zero.mp hKnorm
  have hM_sym : M = (symPartSym3 M : Mat3) := by
    conv_lhs => rw [eq_coe_symPartSym3_add_coe_skewPartSkew3 M]
    rw [show (skewPartSkew3 M : Mat3) = 0 from hKeq, add_zero]
  have hM_symm : M.IsSymm := hM_sym ▸ sym3_coe_isSymm (symPartSym3 M)
  exact hM_symm.eq


/-- Right Cauchy–Green tensor `C = Fᵀ * F` packaged in `Sym3`. -/
noncomputable def rightCauchyGreenSym3 (F : Mat3) : Sym3 :=
  symPartSym3 (Matrix.rightCauchyGreen F)
theorem rightCauchyGreenSym3_def : rightCauchyGreenSym3 = fun F ↦
    symPartSym3 (Matrix.rightCauchyGreen F) := by rfl
@[simp, grind =] theorem coe_rightCauchyGreenSym3 (F : Mat3) :
    (rightCauchyGreenSym3 F : Mat3) = Matrix.rightCauchyGreen F := by
  rw [rightCauchyGreenSym3_def, coe_symPartSym3]
  exact Matrix.infinitesimalStrain_eq_self_of_isSymm <| by
    rw [Matrix.IsSymm, Matrix.rightCauchyGreen_def, Matrix.transpose_mul,
      Matrix.transpose_transpose]

/-- Symmetric square `V²` packaged in `Sym3`. -/
noncomputable def sym3Sq (V : Sym3) : Sym3 := symPartSym3 ((V : Mat3) ^ 2)
theorem sym3Sq_def : sym3Sq = fun V : Sym3 ↦ symPartSym3 ((V : Mat3) ^ 2) := by rfl
@[simp, grind =] theorem coe_sym3Sq (V : Sym3) : (sym3Sq V : Mat3) = (V : Mat3) ^ 2 := by
  rw [sym3Sq_def, coe_symPartSym3]
  exact Matrix.infinitesimalStrain_eq_self_of_isSymm <| by
    rw [Matrix.IsSymm, sq, Matrix.transpose_mul, sym3_coe_transpose]

private lemma sym3Sq_leftStretchOfSym3 {B : Sym3} (hB : B ∈ SymPosDef3) :
    sym3Sq (leftStretchOfSym3 B) = B :=
  Subtype.ext <|
    (coe_sym3Sq (leftStretchOfSym3 B)).trans (leftStretchOfSym3_sq_of_mem_symPosDef3 hB)

private lemma differentiableAt_rightCauchyGreenSym3 (F : Mat3) :
    DifferentiableAt ℝ rightCauchyGreenSym3 F ∧
      ∀ H : Mat3, fderiv ℝ rightCauchyGreenSym3 F H = symPartSym3 (Fᵀ * H + Hᵀ * F) := by
  have heq : ∀ X : Mat3, rightCauchyGreenSym3 X = symPartFrobCLM (transposeCLM X * id X) := fun X ↦
    by rw [rightCauchyGreenSym3_def]; change symPartSym3 (Matrix.rightCauchyGreen X) =
      symPartSym3 (Xᵀ * X); rw [Matrix.rightCauchyGreen_def]
  have hmul := (isBoundedBilinearMap_mat3Mul.hasFDerivAt (transposeCLM F, F)).comp
    (f := fun X : Mat3 ↦ (transposeCLM X, id X)) F
    (transposeCLM.hasFDerivAt.prodMk (hasFDerivAt_id F))
  have hcomp : HasFDerivAt rightCauchyGreenSym3 _ F :=
    (symPartFrobCLM.hasFDerivAt.comp F hmul).congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  refine ⟨hcomp.differentiableAt, fun H ↦ ?_⟩
  have hf := congrArg (fun L ↦ L H) hcomp.fderiv
  change fderiv ℝ rightCauchyGreenSym3 F H =
    symPartSym3 ((isBoundedBilinearMap_mat3Mul.deriv (Fᵀ, F)) (Hᵀ, H)) at hf
  rw [IsBoundedBilinearMap.deriv_apply] at hf; exact hf

private lemma differentiableAt_leftCauchyGreenSym3 (F : Mat3) :
    DifferentiableAt ℝ leftCauchyGreenSym3 F ∧
      ∀ H : Mat3, fderiv ℝ leftCauchyGreenSym3 F H = symPartSym3 (F * Hᵀ + H * Fᵀ) := by
  have heq : ∀ X : Mat3, leftCauchyGreenSym3 X = symPartFrobCLM (id X * transposeCLM X) :=
    fun X ↦ Subtype.ext <| by
      rw [coe_leftCauchyGreenSym3]; change leftCauchyGreen X = (symPartSym3 (X * Xᵀ) : Mat3)
      rw [coe_symPartSym3, ← leftCauchyGreen_apply]
      exact (Matrix.infinitesimalStrain_eq_self_of_isSymm (isSymm_leftCauchyGreen X)).symm
  have hmul := (isBoundedBilinearMap_mat3Mul.hasFDerivAt (F, transposeCLM F)).comp
    (f := fun X : Mat3 ↦ (id X, transposeCLM X)) F
    ((hasFDerivAt_id F).prodMk transposeCLM.hasFDerivAt)
  have hcomp : HasFDerivAt leftCauchyGreenSym3 _ F :=
    (symPartFrobCLM.hasFDerivAt.comp F hmul).congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  refine ⟨hcomp.differentiableAt, fun H ↦ ?_⟩
  have hf := congrArg (fun L ↦ L H) hcomp.fderiv
  change fderiv ℝ leftCauchyGreenSym3 F H =
    symPartSym3 ((isBoundedBilinearMap_mat3Mul.deriv (F, Fᵀ)) (H, Hᵀ)) at hf
  rw [IsBoundedBilinearMap.deriv_apply] at hf; exact hf

private lemma differentiableAt_sym3Sq (V : Sym3) :
    DifferentiableAt ℝ sym3Sq V ∧
      ∀ H : Sym3, fderiv ℝ sym3Sq V H =
        symPartSym3 ((V : Mat3) * (H : Mat3) + (H : Mat3) * (V : Mat3)) := by
  let coeCLM : Sym3 →L[ℝ] Mat3 := IsBoundedLinearMap.toContinuousLinearMap
    (f := fun X : Sym3 ↦ (X : Mat3))
    { map_add := fun _ _ ↦ rfl, map_smul := fun _ _ ↦ rfl,
      bound := ⟨1, zero_lt_one, fun _ ↦ le_of_eq (one_mul _).symm⟩ }
  have heq : ∀ X : Sym3, sym3Sq X = symPartFrobCLM (coeCLM X * coeCLM X) := fun X ↦ by
    rw [sym3Sq_def]; change symPartSym3 ((X : Mat3) ^ 2) = symPartSym3 ((X : Mat3) * (X : Mat3))
    rw [sq]
  have hmul := (isBoundedBilinearMap_mat3Mul.hasFDerivAt (coeCLM V, coeCLM V)).comp
    (f := fun X : Sym3 ↦ (coeCLM X, coeCLM X)) V
    (coeCLM.hasFDerivAt.prodMk coeCLM.hasFDerivAt)
  have hcomp : HasFDerivAt sym3Sq _ V :=
    (symPartFrobCLM.hasFDerivAt.comp V hmul).congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  refine ⟨hcomp.differentiableAt, fun H ↦ ?_⟩
  have hf := congrArg (fun L ↦ L H) hcomp.fderiv
  change fderiv ℝ sym3Sq V H = symPartSym3
    ((isBoundedBilinearMap_mat3Mul.deriv ((V : Mat3), (V : Mat3)))
      ((H : Mat3), (H : Mat3))) at hf
  rw [IsBoundedBilinearMap.deriv_apply] at hf; exact hf

/-- Exact second Piola–Kirchhoff identity `S₂ = 2 D_C W̃(C)` for `W(F) = W̃(Fᵀ F)` (`L2048`). -/
theorem doyleEricksen_secondPiolaStress {W : Mat3 → ℝ} {Wtilde : Sym3 → ℝ} {F : Mat3}
    (hF : F ∈ GL3) (hW : ∀ᶠ X in nhds F, W X = Wtilde (rightCauchyGreenSym3 X))
    (hWtilde : DifferentiableAt ℝ Wtilde (rightCauchyGreenSym3 F)) :
    secondPiolaStress W F = (2 : ℝ) • (sym3Grad Wtilde (rightCauchyGreenSym3 F) : Mat3) := by
  have hFu : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  obtain ⟨hC_diff, hC_fderiv⟩ := differentiableAt_rightCauchyGreenSym3 F
  have hchain := (hWtilde.hasFDerivAt.comp F hC_diff.hasFDerivAt).congr_of_eventuallyEq hW
  have hgrad1 : firstPiolaStress W F =
      (2 : ℝ) • (F * (sym3Grad Wtilde (rightCauchyGreenSym3 F) : Mat3)) := by
    rw [firstPiolaStress_def]
    refine mat3Grad_unique fun H ↦ ?_
    have hfd : fderiv ℝ W F H =
        fderiv ℝ Wtilde (rightCauchyGreenSym3 F) (fderiv ℝ rightCauchyGreenSym3 F H) :=
      congrArg (fun L ↦ L H) hchain.fderiv
    rw [hfd, hC_fderiv H, ← frobenius_inner_sym3Grad]
    set G : Sym3 := sym3Grad Wtilde (rightCauchyGreenSym3 F)
    have hterm : ⟪(G : Mat3), Hᵀ * F⟫_ℝ = ⟪(G : Mat3), Fᵀ * H⟫_ℝ := calc
      ⟪(G : Mat3), Hᵀ * F⟫_ℝ = ⟪(G : Mat3)ᵀ, Hᵀ * F⟫_ℝ := by rw [sym3_coe_transpose]
      _ = ⟪(G : Mat3), (Hᵀ * F)ᵀ⟫_ℝ := frobenius_inner_transpose_left (G : Mat3) (Hᵀ * F)
      _ = ⟪(G : Mat3), Fᵀ * H⟫_ℝ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [frobenius_inner_symPartSym3_left, inner_add_right, hterm, ← two_mul,
      frobenius_inner_mul_right, Matrix.transpose_transpose, ← frob_smul_left]
  rw [secondPiolaStress_def, hgrad1, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hFu, Matrix.one_mul]

/-- Exact **Doyle–Ericksen formula** `σ = (2 / det F) F D_C W̃(C) Fᵀ` (`L2050`). -/
theorem doyleEricksen_cauchyStress {W : Mat3 → ℝ} {Wtilde : Sym3 → ℝ} {F : Mat3} (hF : F ∈ GL3)
    (hW : ∀ᶠ X in nhds F, W X = Wtilde (rightCauchyGreenSym3 X))
    (hWtilde : DifferentiableAt ℝ Wtilde (rightCauchyGreenSym3 F)) :
    cauchyStress W F =
      (2 / F.det) • (F * (sym3Grad Wtilde (rightCauchyGreenSym3 F) : Mat3) * Fᵀ) := by
  rw [cauchyStress_eq_conj_secondPiolaStress W hF,
    doyleEricksen_secondPiolaStress hF hW hWtilde, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1; ring

/-- Spatial Kirchhoff stress identity `τ = 2 D_B W̃(B) B` (`L2052`). -/
theorem spatial_kirchhoffStress_of_leftCauchyGreen {W : Mat3 → ℝ} {WtildeB : Sym3 → ℝ} {F : Mat3}
    (hF : F ∈ GL3) (hW : ∀ᶠ X in nhds F, W X = WtildeB (leftCauchyGreenSym3 X))
    (hWtildeB : DifferentiableAt ℝ WtildeB (leftCauchyGreenSym3 F)) :
    kirchhoffStress W F =
      (2 : ℝ) • ((sym3Grad WtildeB (leftCauchyGreenSym3 F) : Mat3) * leftCauchyGreen F) := by
  obtain ⟨hB_diff, hB_fderiv⟩ := differentiableAt_leftCauchyGreenSym3 F
  have hchain := (hWtildeB.hasFDerivAt.comp F hB_diff.hasFDerivAt).congr_of_eventuallyEq hW
  have hgrad1 : firstPiolaStress W F =
      (2 : ℝ) • ((sym3Grad WtildeB (leftCauchyGreenSym3 F) : Mat3) * F) := by
    rw [firstPiolaStress_def]
    refine mat3Grad_unique fun H ↦ ?_
    have hfd : fderiv ℝ W F H =
        fderiv ℝ WtildeB (leftCauchyGreenSym3 F) (fderiv ℝ leftCauchyGreenSym3 F H) :=
      congrArg (fun L ↦ L H) hchain.fderiv
    rw [hfd, hB_fderiv H, ← frobenius_inner_sym3Grad, frobenius_inner_symPartSym3_left]
    set G : Sym3 := sym3Grad WtildeB (leftCauchyGreenSym3 F)
    have hterm : ⟪(G : Mat3), H * Fᵀ⟫_ℝ = ⟪(G : Mat3), F * Hᵀ⟫_ℝ := calc
      ⟪(G : Mat3), H * Fᵀ⟫_ℝ = ⟪(G : Mat3)ᵀ, H * Fᵀ⟫_ℝ := by rw [sym3_coe_transpose]
      _ = ⟪(G : Mat3), (H * Fᵀ)ᵀ⟫_ℝ := frobenius_inner_transpose_left (G : Mat3) (H * Fᵀ)
      _ = ⟪(G : Mat3), F * Hᵀ⟫_ℝ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [inner_add_right, ← hterm, ← two_mul, frobenius_inner_mul_left_right,
      Matrix.transpose_transpose, ← frob_smul_left]
  rw [kirchhoffStress_eq_firstPiolaStress_mul_transpose W hF, hgrad1, Matrix.smul_mul,
    Matrix.mul_assoc, ← leftCauchyGreen_apply]

/-- Spatial `B`-representation of Cauchy stress `σ = (2 / det F) D_B W̃(B) B` (`L2049`). -/
theorem spatial_cauchyStress_of_leftCauchyGreen {W : Mat3 → ℝ} {WtildeB : Sym3 → ℝ} {F : Mat3}
    (hF : F ∈ GL3) (hW : ∀ᶠ X in nhds F, W X = WtildeB (leftCauchyGreenSym3 X))
    (hWtildeB : DifferentiableAt ℝ WtildeB (leftCauchyGreenSym3 F)) :
    cauchyStress W F =
      (2 / F.det) • ((sym3Grad WtildeB (leftCauchyGreenSym3 F) : Mat3) * leftCauchyGreen F) := by
  calc cauchyStress W F
      = (F.det)⁻¹ • kirchhoffStress W F := by
          rw [kirchhoffStress_def, smul_smul, inv_mul_cancel₀ hF, one_smul]
    _ = (2 / F.det) • ((sym3Grad WtildeB (leftCauchyGreenSym3 F) : Mat3) * leftCauchyGreen F) := by
          rw [spatial_kirchhoffStress_of_leftCauchyGreen hF hW hWtildeB, smul_smul]
          congr 1; ring

/-- Isotropy implies commutation `[D_B f(B), B] = 0` for differentiable `f : Sym3 → ℝ`. -/
theorem sym3Grad_comm_of_isIsotropicScalar {f : Sym3 → ℝ} (hf_iso : IsIsotropicScalar f)
    {X : Sym3} (hf_diff : DifferentiableAt ℝ f X) :
    (sym3Grad f X : Mat3) * (X : Mat3) = (X : Mat3) * (sym3Grad f X : Mat3) := by
  set G : Mat3 := (sym3Grad f X : Mat3)
  have hcomm_orth : ∀ Ω : Skew3, ⟪G * (X : Mat3) - (X : Mat3) * G, (Ω : Mat3)⟫_ℝ = 0 := by
    intro Ω
    have hconst : (fun s : ℝ ↦ f (conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) X)) =
        fun _ ↦ f X := funext fun s ↦
      (isIsotropicScalar_iff f).mp hf_iso ⟨_, exp_smul_skew3_mem_orthogonalGroup Ω s⟩ X
    have hd0 : HasDerivAt (fun s : ℝ ↦ f (conjSym3 (NormedSpace.exp (s • (Ω : Mat3))) X)) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 (f X)
    have hX0 : conjSym3 (NormedSpace.exp ((0 : ℝ) • (Ω : Mat3))) X = X :=
      Subtype.ext <| by simp [coe_conjSym3]
    have hd1 := ((hX0 ▸ hf_diff.hasFDerivAt).comp_hasDerivAt 0
      (hasDerivAt_conjSym3_exp_skew_zero Ω X)).unique hd0
    rw [hX0] at hd1
    have h0 : ⟪G, (symPartSym3 ((Ω : Mat3) * (X : Mat3) - (X : Mat3) * (Ω : Mat3)) : Mat3)⟫_ℝ =
        0 := (frobenius_inner_sym3Grad f X _).trans hd1
    rw [frobenius_inner_symPartSym3_left] at h0
    have hcomm_id : ⟪G, (Ω : Mat3) * (X : Mat3) - (X : Mat3) * (Ω : Mat3)⟫_ℝ =
        ⟪G * (X : Mat3) - (X : Mat3) * G, (Ω : Mat3)⟫_ℝ := by
      rw [inner_sub_right, frobenius_inner_mul_left_right, frobenius_inner_mul_right,
        sym3_coe_transpose, ← inner_sub_left]
    exact hcomm_id ▸ h0
  have hskew : (G * (X : Mat3) - (X : Mat3) * G)ᵀ = -(G * (X : Mat3) - (X : Mat3) * G) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sym3_coe_transpose,
      sym3_coe_transpose]; abel
  have heq : G * (X : Mat3) - (X : Mat3) * G = 0 := inner_self_eq_zero.mp <| by
    simpa only [coe_skewPartSkew3, Matrix.infinitesimalRotation_eq_self_of_transpose_eq_neg hskew]
      using hcomm_orth (skewPartSkew3 (G * (X : Mat3) - (X : Mat3) * G))
  exact sub_eq_zero.mp heq

private lemma sym3Grad_leftStretch_eq_two_mul_mul {WtildeB WtildeV : Sym3 → ℝ} {B : Sym3}
    (hB : B ∈ SymPosDef3) (hWtildeB : DifferentiableAt ℝ WtildeB B)
    (hWtildeB_iso : IsIsotropicScalar WtildeB)
    (hWV : ∀ᶠ X in nhds (leftStretchOfSym3 B), WtildeV X = WtildeB (sym3Sq X)) :
    (sym3Grad WtildeV (leftStretchOfSym3 B) : Mat3) =
      (2 : ℝ) • ((sym3Grad WtildeB B : Mat3) * (leftStretchOfSym3 B : Mat3)) := by
  let V := leftStretchOfSym3 B
  have hBsq : sym3Sq V = B := sym3Sq_leftStretchOfSym3 hB
  have hWtildeB_V : DifferentiableAt ℝ WtildeB (sym3Sq V) := by rwa [hBsq]
  obtain ⟨hsq_diff, hsq_fderiv⟩ := differentiableAt_sym3Sq V
  have hchain := (hWtildeB_V.hasFDerivAt.comp V hsq_diff.hasFDerivAt).congr_of_eventuallyEq hWV
  have hGB_comm_B : Matrix.adCommutator (B : Mat3) (sym3Grad WtildeB B : Mat3) = 0 := by
    rw [Matrix.adCommutator_apply,
      ← sym3Grad_comm_of_isIsotropicScalar hWtildeB_iso hWtildeB, sub_self]
  have hGB_comm_V : (sym3Grad WtildeB B : Mat3) * (V : Mat3) =
      (V : Mat3) * (sym3Grad WtildeB B : Mat3) := by
    have hVcomm := (adCommutator_eq_zero_iff_sqrt_adCommutator_eq_zero hB
      (sym3Grad WtildeB B)).mp hGB_comm_B
    rw [Matrix.adCommutator_apply, ← coe_leftStretchOfSym3 B] at hVcomm
    exact (sub_eq_zero.mp hVcomm).symm
  have hGV_sym : ((2 : ℝ) • ((sym3Grad WtildeB B : Mat3) * (V : Mat3))).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, sym3_coe_transpose,
      sym3_coe_transpose, hGB_comm_V]
  let GV : Sym3 := mkSym3 ((2 : ℝ) • ((sym3Grad WtildeB B : Mat3) * (V : Mat3))) hGV_sym
  change (sym3Grad WtildeV V : Mat3) = (GV : Mat3)
  congr 1
  refine sym3Grad_unique fun H ↦ ?_
  have hfd : fderiv ℝ WtildeV V H = fderiv ℝ WtildeB (sym3Sq V) (fderiv ℝ sym3Sq V H) :=
    congrArg (fun L ↦ L H) hchain.fderiv
  rw [hfd, hsq_fderiv H, hBsq, ← frobenius_inner_sym3Grad, frobenius_inner_symPartSym3_left]
  set GB : Mat3 := (sym3Grad WtildeB B : Mat3)
  rw [inner_add_right, frobenius_inner_mul_right, frobenius_inner_mul_left_right,
    sym3_coe_transpose, ← hGB_comm_V, ← two_mul, ← frob_smul_left]; rfl

/-- Spatial `V`-representation of Cauchy stress `σ = (1 / det F) D_V W̃_V(V) V` (`L2049`). -/
theorem spatial_cauchyStress_of_leftStretch {W : Mat3 → ℝ} {WtildeB WtildeV : Sym3 → ℝ}
    {F : Mat3} (hF : F ∈ GL3) (hW : ∀ᶠ X in nhds F, W X = WtildeB (leftCauchyGreenSym3 X))
    (hWtildeB : DifferentiableAt ℝ WtildeB (leftCauchyGreenSym3 F))
    (hWtildeB_iso : IsIsotropicScalar WtildeB)
    (hWV : ∀ᶠ X in nhds (leftStretchOfSym3 (leftCauchyGreenSym3 F)),
      WtildeV X = WtildeB (sym3Sq X)) :
    cauchyStress W F = (F.det)⁻¹ •
      ((sym3Grad WtildeV (leftStretchOfSym3 (leftCauchyGreenSym3 F)) : Mat3) * leftStretch F) := by
  have hB : leftCauchyGreenSym3 F ∈ SymPosDef3 := (leftCauchyGreenSym3_mem_symPosDef3_iff F).mpr hF
  have hgradV := sym3Grad_leftStretch_eq_two_mul_mul hB hWtildeB hWtildeB_iso hWV
  rw [spatial_cauchyStress_of_leftCauchyGreen hF hW hWtildeB, hgradV, Matrix.smul_mul,
    Matrix.mul_assoc, ← coe_leftStretchOfSym3_leftCauchyGreenSym3 F, ← sq,
    leftStretchOfSym3_sq_of_mem_symPosDef3 hB, coe_leftCauchyGreenSym3, smul_smul]
  congr 1; ring

private lemma sym3Grad_log_comp_eq_inv_mul {What : Sym3 → ℝ} {V : Sym3} (hV : V ∈ SymPosDef3)
    (hWhat : DifferentiableAt ℝ What (primarySymFun Real.log V))
    (hWhat_iso : IsIsotropicScalar What) :
    (sym3Grad (What ∘ primarySymFun Real.log) V : Mat3) * (V : Mat3) =
      (sym3Grad What (primarySymFun Real.log V) : Mat3) := by
  set Ghat : Sym3 := sym3Grad What (primarySymFun Real.log V)
  have hGhat_comm_log : (Ghat : Mat3) * (primarySymFun Real.log V : Mat3) =
      (primarySymFun Real.log V : Mat3) * (Ghat : Mat3) :=
    sym3Grad_comm_of_isIsotropicScalar hWhat_iso hWhat
  set hH : (V : Mat3).IsHermitian := sym3_coe_isHermitian V
  set U : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2⟩
  have hU_spec : (V : Mat3) = (U : Mat3) * Matrix.diagonal hH.eigenvalues * (U : Mat3)ᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_inv, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hH.spectral_theorem
  have hw_pos : ∀ i : Fin 3, 0 < hH.eigenvalues i := fun i ↦ by
    have hsub : hH = ((mem_symPosDef3_iff V).mp hV).1 := Subsingleton.elim _ _
    exact hsub ▸ ((mem_symPosDef3_iff V).mp hV).eigenvalues_pos i
  have hlogV_spec : (primarySymFun Real.log V : Mat3) =
      (U : Mat3) * Matrix.diagonal (Real.log ∘ hH.eigenvalues) * (U : Mat3)ᵀ := by
    have hVeq : V = conjSym3 (U : Mat3) ⟨Matrix.diagonal hH.eigenvalues,
        mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal hH.eigenvalues)⟩ :=
      Subtype.ext (by rw [coe_conjSym3]; exact hU_spec)
    calc (primarySymFun Real.log V : Mat3)
        = (primarySymFun Real.log (conjSym3 (U : Mat3) ⟨Matrix.diagonal hH.eigenvalues,
            mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal hH.eigenvalues)⟩) : Mat3) := by
              rw [← hVeq]
      _ = (U : Mat3) * Matrix.diagonal (Real.log ∘ hH.eigenvalues) * (U : Mat3)ᵀ :=
            coe_primarySymFun_conj_diagonal Real.log U hH.eigenvalues
  set Gbar : Mat3 := (U : Mat3)ᵀ * (Ghat : Mat3) * (U : Mat3)
  have hGbar_comm_log : Gbar * Matrix.diagonal (Real.log ∘ hH.eigenvalues) =
      Matrix.diagonal (Real.log ∘ hH.eigenvalues) * Gbar := by
    have hconj := congrArg (fun M ↦ (U : Mat3)ᵀ * M * (U : Mat3)) hGhat_comm_log
    have hUTU := mem_orthogonalGroup_fin3_iff'.mp U.2
    have hL : (U : Mat3)ᵀ * ((Ghat : Mat3) * (primarySymFun Real.log V : Mat3)) * (U : Mat3) =
        Gbar * Matrix.diagonal (Real.log ∘ hH.eigenvalues) := by
      rw [hlogV_spec]; dsimp only [Gbar]; simp only [Matrix.mul_assoc]; rw [hUTU, Matrix.mul_one]
    have hR : (U : Mat3)ᵀ * ((primarySymFun Real.log V : Mat3) * (Ghat : Mat3)) * (U : Mat3) =
        Matrix.diagonal (Real.log ∘ hH.eigenvalues) * Gbar := by
      rw [hlogV_spec]; dsimp only [Gbar]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Mat3)ᵀ (U : Mat3), hUTU, Matrix.one_mul]
    rwa [hL, hR] at hconj
  have hGbar_zero {i j : Fin 3} (hij : hH.eigenvalues i ≠ hH.eigenvalues j) : Gbar i j = 0 := by
    have he := congrFun (congrFun hGbar_comm_log i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply] at he
    have hlog_ne : Real.log (hH.eigenvalues i) - Real.log (hH.eigenvalues j) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hij ((Real.log_injOn_pos (hw_pos i) (hw_pos j)) h)
    have hprod : (Real.log (hH.eigenvalues j) - Real.log (hH.eigenvalues i)) * Gbar i j = 0 := by
      linarith
    exact (mul_eq_zero.mp hprod).resolve_left fun h ↦ hlog_ne (by linarith)
  have hGbar_comm_w : Gbar * Matrix.diagonal hH.eigenvalues =
      Matrix.diagonal hH.eigenvalues * Gbar := by
    ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : hH.eigenvalues i = hH.eigenvalues j
    · rw [hij, mul_comm]
    · rw [hGbar_zero hij, zero_mul, mul_zero]
  have hGhat_comm_V : (Ghat : Mat3) * (V : Mat3) = (V : Mat3) * (Ghat : Mat3) := by
    have hUUT := mem_orthogonalGroup_fin3_iff.mp U.2
    have hc := congrArg (fun M ↦ (U : Mat3) * M * (U : Mat3)ᵀ) hGbar_comm_w
    have hL : (U : Mat3) * (Gbar * Matrix.diagonal hH.eigenvalues) * (U : Mat3)ᵀ =
        (Ghat : Mat3) * (V : Mat3) := by
      conv_rhs => rw [hU_spec]
      dsimp only [Gbar]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Mat3) (U : Mat3)ᵀ, hUUT, Matrix.one_mul]
    have hR : (U : Mat3) * (Matrix.diagonal hH.eigenvalues * Gbar) * (U : Mat3)ᵀ =
        (V : Mat3) * (Ghat : Mat3) := by
      conv_rhs => rw [hU_spec]
      dsimp only [Gbar]; simp only [Matrix.mul_assoc]; rw [hUUT, Matrix.mul_one]
    rwa [hL, hR] at hc
  have hVdet : IsUnit (V : Mat3).det :=
    isUnit_iff_ne_zero.mpr ((mem_symPosDef3_iff V).mp hV).det_pos.ne'
  have hVinv_sym : ((V : Mat3)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, sym3_coe_transpose]
  have hVinv_comm : (V : Mat3)⁻¹ * (Ghat : Mat3) = (Ghat : Mat3) * (V : Mat3)⁻¹ := calc
    (V : Mat3)⁻¹ * (Ghat : Mat3)
        = (V : Mat3)⁻¹ * ((Ghat : Mat3) * ((V : Mat3) * (V : Mat3)⁻¹)) := by
            rw [Matrix.mul_nonsing_inv _ hVdet, Matrix.mul_one]
    _ = ((V : Mat3)⁻¹ * (V : Mat3)) * (Ghat : Mat3) * (V : Mat3)⁻¹ := by
          rw [← Matrix.mul_assoc (Ghat : Mat3), hGhat_comm_V]; simp only [Matrix.mul_assoc]
    _ = (Ghat : Mat3) * (V : Mat3)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hVdet, Matrix.one_mul]
  have hVinvG_sym : ((V : Mat3)⁻¹ * (Ghat : Mat3)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, sym3_coe_transpose, hVinv_sym.eq, hVinv_comm]
  let VinvG : Sym3 := mkSym3 ((V : Mat3)⁻¹ * (Ghat : Mat3)) hVinvG_sym
  have hlog_cd : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) :=
    (Real.contDiffOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne').of_le le_top
  have hlog_deriv := hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hlog_cd
    (spectrum_subset_Ioi_of_mem_symPosDef3 hV)
  have hcomp_deriv := hWhat.hasFDerivAt.comp V hlog_deriv
  have hVinv_spec : (U : Mat3)ᵀ * (V : Mat3)⁻¹ * (U : Mat3) =
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) := by
    have hVinv_eq : (V : Mat3)⁻¹ =
        (U : Mat3) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * (U : Mat3)ᵀ :=
      Matrix.inv_eq_right_inv (calc
        (V : Mat3) * ((U : Mat3) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * (U : Mat3)ᵀ)
            = ((U : Mat3) * Matrix.diagonal hH.eigenvalues * (U : Mat3)ᵀ) *
                ((U : Mat3) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * (U : Mat3)ᵀ) := by
                  conv_lhs => arg 1; rw [hU_spec]
          _ = (U : Mat3) * Matrix.diagonal hH.eigenvalues * ((U : Mat3)ᵀ * (U : Mat3)) *
                Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * (U : Mat3)ᵀ := by
                  simp only [Matrix.mul_assoc]
          _ = (U : Mat3) * (Matrix.diagonal hH.eigenvalues *
                Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹)) * (U : Mat3)ᵀ := by
                  rw [mem_orthogonalGroup_fin3_iff'.mp U.2, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
          _ = 1 := by
                  rw [Matrix.diagonal_mul_diagonal]
                  have hd1 : (fun i ↦ hH.eigenvalues i * (hH.eigenvalues i)⁻¹) = 1 :=
                    funext fun i ↦ mul_inv_cancel₀ (hw_pos i).ne'
                  rw [hd1, Matrix.diagonal_one', Matrix.mul_one,
                    mem_orthogonalGroup_fin3_iff.mp U.2])
    rw [hVinv_eq]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Mat3)ᵀ (U : Mat3), mem_orthogonalGroup_fin3_iff'.mp U.2,
      Matrix.one_mul, Matrix.mul_one]
  have hgrad_eq : sym3Grad (What ∘ primarySymFun Real.log) V = VinvG := by
    refine sym3Grad_unique fun H ↦ ?_
    have hfd : fderiv ℝ (What ∘ primarySymFun Real.log) V H =
        (fderiv ℝ What (primarySymFun Real.log V)) (primarySymFunCLM Real.log V H) :=
      congrArg (fun L ↦ L H) hcomp_deriv.fderiv
    rw [hfd, ← frobenius_inner_sym3Grad, coe_primarySymFunCLM_apply, Matrix.daleckiiKreinCLM_apply]
    dsimp only; rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    set Hbar : Mat3 := (U : Mat3)ᵀ * (H : Mat3) * (U : Mat3)
    have hconj_GH : ⟪(Ghat : Mat3), (U : Mat3) *
        ((Matrix.dividedDiffMatrix Real.log (V : Mat3) hH).map (algebraMap ℝ ℝ) ⊙ Hbar) *
          (U : Mat3)ᵀ⟫_ℝ =
        ⟪Gbar, (Matrix.dividedDiffMatrix Real.log (V : Mat3) hH).map
          (algebraMap ℝ ℝ) ⊙ Hbar⟫_ℝ := by
      have hU_conj : (U : Mat3)ᵀ * ((U : Mat3) *
          ((Matrix.dividedDiffMatrix Real.log (V : Mat3) hH).map (algebraMap ℝ ℝ) ⊙ Hbar) *
            (U : Mat3)ᵀ) * (U : Mat3) =
          (Matrix.dividedDiffMatrix Real.log (V : Mat3) hH).map (algebraMap ℝ ℝ) ⊙ Hbar := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U : Mat3)ᵀ (U : Mat3), mem_orthogonalGroup_fin3_iff'.mp U.2,
          Matrix.one_mul, Matrix.mul_one]
      rw [← frobenius_inner_conj_transpose U, hU_conj]
    have hconj_VinvG : ⟪(VinvG : Mat3), (H : Mat3)⟫_ℝ =
        ⟪Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Gbar, Hbar⟫_ℝ := by
      rw [← frobenius_inner_conj_transpose U]
      congr 1; dsimp only [VinvG, mkSym3]; rw [← hVinv_spec]; dsimp only [Gbar]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Mat3) (U : Mat3)ᵀ, mem_orthogonalGroup_fin3_iff.mp U.2,
        Matrix.one_mul]
    rw [hconj_GH, hconj_VinvG, frobenius_inner_mat3_eq_trace_transpose_mul,
      frobenius_inner_mat3_eq_trace_transpose_mul, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.hadamard_apply,
      Matrix.map_apply, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hdm : (∑ j_1 : Fin 3, Matrix.diagonal (fun k ↦ (hH.eigenvalues k)⁻¹) i j_1 * Gbar j_1 j) =
        (hH.eigenvalues i)⁻¹ * Gbar i j := by
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq]
    rw [hdm]
    by_cases hij : hH.eigenvalues i = hH.eigenvalues j
    · have hd_eq : Matrix.dividedDiffMatrix Real.log (V : Mat3) hH i j =
          (hH.eigenvalues i)⁻¹ := by
        rw [Matrix.dividedDiffMatrix_apply, hij, dslope_same, Real.deriv_log, ← hij]
      rw [hd_eq]; ring
    · rw [hGbar_zero hij]; ring
  rw [hgrad_eq]
  change (V : Mat3)⁻¹ * (Ghat : Mat3) * (V : Mat3) = (Ghat : Mat3)
  rw [hVinv_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVdet, Matrix.mul_one]

/-- **Richter formula** for Kirchhoff stress `τ = D_{log V} Ŵ(log V)` (`L2053`). -/
theorem richter_kirchhoffStress {W : Mat3 → ℝ} {WtildeB What : Sym3 → ℝ} {F : Mat3}
    (hF : F ∈ GL3) (hW : ∀ᶠ X in nhds F, W X = WtildeB (leftCauchyGreenSym3 X))
    (hWtildeB : DifferentiableAt ℝ WtildeB (leftCauchyGreenSym3 F))
    (hWtildeB_iso : IsIsotropicScalar WtildeB)
    (hWV : ∀ᶠ X in nhds (leftStretchOfSym3 (leftCauchyGreenSym3 F)),
      What (primarySymFun Real.log X) = WtildeB (sym3Sq X))
    (hWhat : DifferentiableAt ℝ What
      (primarySymFun Real.log (leftStretchOfSym3 (leftCauchyGreenSym3 F))))
    (hWhat_iso : IsIsotropicScalar What) :
    kirchhoffStress W F =
      (sym3Grad What (primarySymFun Real.log (leftStretchOfSym3 (leftCauchyGreenSym3 F))) :
        Mat3) := by
  let B := leftCauchyGreenSym3 F
  let V := leftStretchOfSym3 B
  have hB : B ∈ SymPosDef3 := (leftCauchyGreenSym3_mem_symPosDef3_iff F).mpr hF
  have hV : V ∈ SymPosDef3 := (leftStretchOfSym3_mem_symPosDef3_iff B).mpr hB
  have hgradV := sym3Grad_leftStretch_eq_two_mul_mul (WtildeV := What ∘ primarySymFun Real.log)
    hB hWtildeB hWtildeB_iso hWV
  have hgrad_log := sym3Grad_log_comp_eq_inv_mul hV hWhat hWhat_iso
  rw [spatial_kirchhoffStress_of_leftCauchyGreen hF hW hWtildeB, ← coe_leftCauchyGreenSym3 F,
    ← leftStretchOfSym3_sq_of_mem_symPosDef3 hB, sq, ← Matrix.mul_assoc, ← Matrix.smul_mul,
    ← hgradV]
  exact hgrad_log

/-- **Richter formula** for Cauchy stress `σ = (1 / det F) D_{log V} Ŵ(log V)` (`L2049`). -/
theorem richter_cauchyStress {W : Mat3 → ℝ} {WtildeB What : Sym3 → ℝ} {F : Mat3} (hF : F ∈ GL3)
    (hW : ∀ᶠ X in nhds F, W X = WtildeB (leftCauchyGreenSym3 X))
    (hWtildeB : DifferentiableAt ℝ WtildeB (leftCauchyGreenSym3 F))
    (hWtildeB_iso : IsIsotropicScalar WtildeB)
    (hWV : ∀ᶠ X in nhds (leftStretchOfSym3 (leftCauchyGreenSym3 F)),
      What (primarySymFun Real.log X) = WtildeB (sym3Sq X))
    (hWhat : DifferentiableAt ℝ What
      (primarySymFun Real.log (leftStretchOfSym3 (leftCauchyGreenSym3 F))))
    (hWhat_iso : IsIsotropicScalar What) :
    cauchyStress W F = (F.det)⁻¹ •
      (sym3Grad What (primarySymFun Real.log (leftStretchOfSym3 (leftCauchyGreenSym3 F))) :
        Mat3) := by
  rw [← richter_kirchhoffStress hF hW hWtildeB hWtildeB_iso hWV hWhat hWhat_iso,
    kirchhoffStress_def, smul_smul, inv_mul_cancel₀ hF, one_smul]

private lemma isOrthogonal_diagSign (r : Fin 3) :
    Matrix.diagonal (fun a : Fin 3 ↦ if a = r then (-1 : ℝ) else 1) ∈
      Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_fin3_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> norm_num
  · simp [Matrix.diagonal, hij]

private lemma sym3Grad_conj_diagonal_offDiag {WtildeB WtildeV : Sym3 → ℝ} {V : Sym3}
    {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {μ : Fin 3 → ℝ}
    (hWtildeB_iso : IsIsotropicScalar WtildeB)
    (hWV : ∀ᶠ X in nhds V, WtildeV X = WtildeB (sym3Sq X))
    (hWtildeV_diff : DifferentiableAt ℝ WtildeV V)
    (hV_eq : (V : Mat3) = (Q : Mat3) * Matrix.diagonal μ * (Q : Mat3)ᵀ)
    {r c : Fin 3} (hrc : r ≠ c) :
    ((Q : Mat3)ᵀ * (sym3Grad WtildeV V : Mat3) * (Q : Mat3)) r c = 0 := by
  let J : Mat3 := Matrix.diagonal (fun a : Fin 3 ↦ if a = r then (-1 : ℝ) else 1)
  have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin 3) ℝ := isOrthogonal_diagSign r
  let Pmat : Mat3 := (Q : Mat3) * J * (Q : Mat3)ᵀ
  have hP_orth : Pmat ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_fin3_iff]
    have hJT : Jᵀ = J := Matrix.diagonal_transpose _
    have hQTQ := mem_orthogonalGroup_fin3_iff'.mp Q.2
    have hQQT := mem_orthogonalGroup_fin3_iff.mp Q.2
    have hJJ : J * J = 1 := by simpa only [hJT] using mem_orthogonalGroup_fin3_iff.mp hJ_orth
    calc ((Q : Mat3) * J * (Q : Mat3)ᵀ) * ((Q : Mat3) * J * (Q : Mat3)ᵀ)ᵀ
        = (Q : Mat3) * J * ((Q : Mat3)ᵀ * (Q : Mat3)) * J * (Q : Mat3)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJT]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQTQ, Matrix.mul_one, Matrix.mul_assoc (Q : Mat3) J J, hJJ, Matrix.mul_one,
            hQQT]
  let P : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨Pmat, hP_orth⟩
  have hPT : (P : Mat3)ᵀ = (Q : Mat3) * J * (Q : Mat3)ᵀ := by
    dsimp only [P, Pmat]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    dsimp only [J]; simp only [Matrix.mul_assoc]
  have hPV : conjSym3 (P : Mat3) V = V := Subtype.ext <| by
    have hQTQ := mem_orthogonalGroup_fin3_iff'.mp Q.2
    have hJVJ : J * Matrix.diagonal μ * J = Matrix.diagonal μ := by
      dsimp only [J]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> ring
      · simp [Matrix.diagonal, hij]
    rw [coe_conjSym3, hV_eq, hPT]
    calc ((Q : Mat3) * J * (Q : Mat3)ᵀ) * ((Q : Mat3) * Matrix.diagonal μ * (Q : Mat3)ᵀ) *
          ((Q : Mat3) * J * (Q : Mat3)ᵀ)
        = (Q : Mat3) * J * ((Q : Mat3)ᵀ * (Q : Mat3)) * Matrix.diagonal μ *
            ((Q : Mat3)ᵀ * (Q : Mat3)) * J * (Q : Mat3)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (Q : Mat3) * (J * Matrix.diagonal μ * J) * (Q : Mat3)ᵀ := by
            rw [hQTQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (Q : Mat3) * Matrix.diagonal μ * (Q : Mat3)ᵀ := by rw [hJVJ]
  let conjP : Sym3 →L[ℝ] Sym3 := IsBoundedLinearMap.toContinuousLinearMap
    (f := fun X : Sym3 ↦ conjSym3 (P : Mat3) X)
    { map_add := fun X Y ↦ Subtype.ext <| by
        simp only [coe_conjSym3, AddSubgroup.coe_add, Matrix.mul_add, Matrix.add_mul]
      map_smul := fun c X ↦ Subtype.ext <| by
        simp only [coe_smul_sym3, coe_conjSym3, Matrix.mul_smul, Matrix.smul_mul]
      bound := ⟨1, zero_lt_one, fun X ↦ by
        have hnorm : ‖conjSym3 (P : Mat3) X‖ = ‖(P : Mat3) * (X : Mat3) * (P : Mat3)ᵀ‖ := by
          change ‖(conjSym3 (P : Mat3) X : Mat3)‖ = _; rw [coe_conjSym3]
        have hnormX : ‖(X : Mat3)‖ = ‖X‖ := rfl
        rw [one_mul, hnorm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
          ← real_inner_self_eq_norm_sq, frobenius_inner_conj, real_inner_self_eq_norm_sq, hnormX]⟩ }
  have hconjP_eq : ∀ X : Sym3, conjP X = conjSym3 (P : Mat3) X := fun _ ↦ rfl
  have hev_conj : ∀ᶠ X in nhds V, WtildeV (conjP X) = WtildeV X := by
    have hcont : ContinuousAt conjP V := conjP.continuous.continuousAt
    rw [ContinuousAt, hconjP_eq V, hPV] at hcont
    filter_upwards [hWV, hcont.eventually hWV] with X hX hPX
    have hsq : sym3Sq (conjP X) = conjSym3 (P : Mat3) (sym3Sq X) := Subtype.ext <| by
      rw [hconjP_eq, coe_sym3Sq, coe_conjSym3, coe_conjSym3, coe_sym3Sq, sq, sq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P : Mat3)ᵀ (P : Mat3), mem_orthogonalGroup_fin3_iff'.mp P.2,
        Matrix.one_mul]
    rw [hPX, hsq, (isIsotropicScalar_iff WtildeB).mp hWtildeB_iso P (sym3Sq X), hX]
  have hf_eq : (fderiv ℝ WtildeV V).comp conjP = fderiv ℝ WtildeV V := by
    have hcomp : HasFDerivAt (fun X ↦ WtildeV (conjP X))
        ((fderiv ℝ WtildeV (conjP V)).comp conjP) V :=
      (by rwa [hconjP_eq V, hPV] : DifferentiableAt ℝ WtildeV (conjP V)).hasFDerivAt.comp V
        conjP.hasFDerivAt
    rw [hconjP_eq V, hPV] at hcomp
    exact (hcomp.congr_of_eventuallyEq (hev_conj.mono fun _ h ↦ h.symm)).fderiv.symm
  let E : Sym3 := symPartSym3 (mat3Unit r c)
  let H : Sym3 := conjSym3 (Q : Mat3) E
  have hcoeE : (E : Mat3) = (1 / 2 : ℝ) • (mat3Unit r c + mat3Unit c r) := by
    dsimp only [E]; rw [coe_symPartSym3, Matrix.infinitesimalStrain_def, mat3Unit_transpose]
  have hJEJ : J * (E : Mat3) * J = -(E : Mat3) := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, hcoeE]
    simp only [Matrix.smul_apply, Matrix.add_apply, mat3Unit_apply, smul_eq_mul]
    by_cases hir : i = r <;> by_cases hjr : j = r
    · subst hir; subst hjr; simp [hrc]
    · subst hir; simp only [hjr, ↓reduceIte]; ring
    · subst hjr; simp only [hir, ↓reduceIte]; ring
    · simp [hir, hjr]
  have hconjP_H : conjP H = -H := Subtype.ext <| by
    have hQTQ := mem_orthogonalGroup_fin3_iff'.mp Q.2
    rw [hconjP_eq, coe_conjSym3, AddSubgroup.coe_neg, coe_conjSym3, hPT]
    calc ((Q : Mat3) * J * (Q : Mat3)ᵀ) * ((Q : Mat3) * (E : Mat3) * (Q : Mat3)ᵀ) *
          ((Q : Mat3) * J * (Q : Mat3)ᵀ)
        = (Q : Mat3) * J * ((Q : Mat3)ᵀ * (Q : Mat3)) * (E : Mat3) *
            ((Q : Mat3)ᵀ * (Q : Mat3)) * J * (Q : Mat3)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (Q : Mat3) * (J * (E : Mat3) * J) * (Q : Mat3)ᵀ := by
            rw [hQTQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = -((Q : Mat3) * (E : Mat3) * (Q : Mat3)ᵀ) := by rw [hJEJ, Matrix.mul_neg, Matrix.neg_mul]
  have hf_zero : fderiv ℝ WtildeV V H = 0 := by
    have h1 := congrArg (fun L : Sym3 →L[ℝ] ℝ ↦ L H) hf_eq
    rw [ContinuousLinearMap.comp_apply, hconjP_H, map_neg] at h1; linarith
  have hf_inner : fderiv ℝ WtildeV V H =
      ((Q : Mat3)ᵀ * (sym3Grad WtildeV V : Mat3) * (Q : Mat3)) r c := by
    rw [← frobenius_inner_sym3Grad]; dsimp only [H]
    have hQEQ : (Q : Mat3)ᵀ * ((Q : Mat3) * (E : Mat3) * (Q : Mat3)ᵀ) * (Q : Mat3) =
        (E : Mat3) := by
      have hQTQ := mem_orthogonalGroup_fin3_iff'.mp Q.2
      simp only [Matrix.mul_assoc]
      rw [hQTQ, Matrix.mul_one, ← Matrix.mul_assoc (Q : Mat3)ᵀ (Q : Mat3), hQTQ, Matrix.one_mul]
    set M : Mat3 := (Q : Mat3)ᵀ * (sym3Grad WtildeV V : Mat3) * (Q : Mat3)
    have hsymM : M.IsSymm := by
      dsimp only [M]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, sym3_coe_transpose, Matrix.mul_assoc]
    change ⟪(sym3Grad WtildeV V : Mat3), (conjSym3 (Q : Mat3) E : Mat3)⟫_ℝ = M r c
    rw [coe_conjSym3, ← frobenius_inner_conj_transpose Q (sym3Grad WtildeV V : Mat3), hQEQ]
    change ⟪M, (E : Mat3)⟫_ℝ = M r c
    rw [hcoeE, frob_smul_right, inner_add_right, real_inner_comm (mat3Unit r c),
      real_inner_comm (mat3Unit c r), frobenius_inner_mat3Unit_left,
      frobenius_inner_mat3Unit_left, hsymM.apply c r]; ring
  exact hf_inner.symm.trans hf_zero

private lemma principalStress_deriv_helpers {WtildeV : Sym3 → ℝ} {V : Sym3}
    {g ghat : (Fin 3 → ℝ) → ℝ} {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {μ : Fin 3 → ℝ}
    (hV_eq : V = conjDiagCLM Q μ) (hWtildeV_diff : DifferentiableAt ℝ WtildeV V)
    (hμ_pos : ∀ k : Fin 3, 0 < μ k)
    (hg_eq : ∀ᶠ v in nhds μ, WtildeV (conjSym3 (Q : Mat3) (diagSym3 v)) = g v)
    (hghat_eq : ∀ᶠ v in nhds μ, g v = ghat (fun k ↦ Real.log (v k)))
    (hghat_diff : DifferentiableAt ℝ ghat (fun k ↦ Real.log (μ k))) (i : Fin 3) :
    ((Q : Mat3)ᵀ * (sym3Grad WtildeV V : Mat3) * (Q : Mat3)) i i = fderiv ℝ g μ (Pi.single i 1) ∧
    μ i * fderiv ℝ g μ (Pi.single i 1) =
      fderiv ℝ ghat (fun k ↦ Real.log (μ k)) (Pi.single i 1) := by
  have hg_conj : ∀ᶠ v in nhds μ, WtildeV (conjDiagCLM Q v) = g v := by
    filter_upwards [hg_eq] with v hv
    have hdv : conjDiagCLM Q v = conjSym3 (Q : Mat3) (diagSym3 v) := Subtype.ext <| by
      rw [coe_conjDiagCLM, coe_conjSym3, coe_diagSym3]
    rwa [hdv]
  have hV_diff' : DifferentiableAt ℝ WtildeV (conjDiagCLM Q μ) := hV_eq ▸ hWtildeV_diff
  have hcomp_g := (hV_diff'.hasFDerivAt.comp μ (conjDiagCLM Q).hasFDerivAt).congr_of_eventuallyEq
    (hg_conj.mono fun _ h ↦ h.symm)
  have hgf : fderiv ℝ g μ (Pi.single i 1) =
      fderiv ℝ WtildeV V (conjDiagCLM Q (Pi.single i 1)) := by
    have hf := congrArg (fun L ↦ L (Pi.single i 1)) hcomp_g.fderiv
    rw [← hV_eq] at hf; exact hf
  have hg_ii : ((Q : Mat3)ᵀ * (sym3Grad WtildeV V : Mat3) * (Q : Mat3)) i i =
      fderiv ℝ g μ (Pi.single i 1) := by
    rw [hgf, ← frobenius_inner_sym3Grad, coe_conjDiagCLM,
      ← frobenius_inner_conj_transpose Q (sym3Grad WtildeV V : Mat3)]
    have hQTQ := mem_orthogonalGroup_fin3_iff'.mp Q.2
    have hQ_conj : (Q : Mat3)ᵀ * ((Q : Mat3) * Matrix.diagonal (Pi.single i 1) * (Q : Mat3)ᵀ) *
        (Q : Mat3) = Matrix.diagonal (Pi.single i 1) := by
      simp only [Matrix.mul_assoc]
      rw [hQTQ, Matrix.mul_one, ← Matrix.mul_assoc (Q : Mat3)ᵀ (Q : Mat3), hQTQ, Matrix.one_mul]
    set G : Mat3 := (Q : Mat3)ᵀ * (sym3Grad WtildeV V : Mat3) * (Q : Mat3)
    have hG_sym : G.IsSymm := by
      dsimp only [G]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, sym3_coe_transpose, Matrix.mul_assoc]
    change G i i = ⟪G, (Q : Mat3)ᵀ * ((Q : Mat3) * Matrix.diagonal (Pi.single i 1) * (Q : Mat3)ᵀ) *
      (Q : Mat3)⟫_ℝ
    rw [hQ_conj, frobenius_inner_mat3_eq_trace_transpose_mul, hG_sym.eq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_diagonal]; symm
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, mul_one]
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let logMap : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v k ↦ Real.log (v k)
  let logDeriv : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun k ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (μ k)⁻¹).comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k)
  have hlogVec : HasFDerivAt logMap logDeriv μ := hasFDerivAt_pi.mpr fun k ↦
    ((Real.hasDerivAt_log (hμ_pos k).ne').hasFDerivAt.comp
      (f := fun v : Fin 3 → ℝ ↦ v k) μ (hasFDerivAt_apply k μ) :
      HasFDerivAt (fun v : Fin 3 → ℝ ↦ Real.log (v k))
        (((ContinuousLinearMap.id ℝ ℝ).smulRight (μ k)⁻¹).comp
          (ContinuousLinearMap.proj k)) μ)
  have hcomp_ghat := (hghat_diff.hasFDerivAt.comp μ hlogVec).congr_of_eventuallyEq hghat_eq
  have hlogDeriv_single : logDeriv (Pi.single i 1) = (μ i)⁻¹ • Pi.single i (1 : ℝ) := by
    ext k
    simp only [logDeriv, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  have hg_ghat : fderiv ℝ g μ (Pi.single i 1) =
      (μ i)⁻¹ * fderiv ℝ ghat (logMap μ) (Pi.single i 1) := by
    have hf := congrArg (fun L ↦ L (Pi.single i 1)) hcomp_ghat.fderiv
    change fderiv ℝ g μ (Pi.single i 1) =
      (fderiv ℝ ghat (logMap μ)) (logDeriv (Pi.single i 1)) at hf
    rw [hlogDeriv_single, map_smul, smul_eq_mul] at hf; exact hf
  refine ⟨hg_ii, ?_⟩
  rw [hg_ghat, ← mul_assoc, mul_inv_cancel₀ (hμ_pos i).ne', one_mul]

/-- Principal Kirchhoff stress diagonalization `τ = Q diag(τ_i) Qᵀ` and formulas
`τ_i = λ_i ∂g/∂λ_i = ∂ĝ/∂(log λ_i)` (`L2056`). -/
theorem principalKirchhoffStress_eq_deriv {W : Mat3 → ℝ} {WtildeB WtildeV : Sym3 → ℝ}
    {g ghat : (Fin 3 → ℝ) → ℝ} {F : Mat3} {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {μ : Fin 3 → ℝ}
    (hF : F ∈ GL3) (hW : ∀ᶠ X in nhds F, W X = WtildeB (leftCauchyGreenSym3 X))
    (hWtildeB : DifferentiableAt ℝ WtildeB (leftCauchyGreenSym3 F))
    (hWtildeB_iso : IsIsotropicScalar WtildeB)
    (hWV : ∀ᶠ X in nhds (leftStretchOfSym3 (leftCauchyGreenSym3 F)), WtildeV X = WtildeB (sym3Sq X))
    (hμ_pos : ∀ k : Fin 3, 0 < μ k)
    (hV_diag : leftStretch F = (Q : Mat3) * Matrix.diagonal μ * (Q : Mat3)ᵀ)
    (hg_eq : ∀ᶠ v in nhds μ, WtildeV (conjSym3 (Q : Mat3) (diagSym3 v)) = g v)
    (hghat_eq : ∀ᶠ v in nhds μ, g v = ghat (fun k ↦ Real.log (v k)))
    (hghat_diff : DifferentiableAt ℝ ghat (fun k ↦ Real.log (μ k))) :
    (let τ_eig : Fin 3 → ℝ := fun i ↦ μ i * fderiv ℝ g μ (Pi.single i 1)
     kirchhoffStress W F = (Q : Mat3) * Matrix.diagonal τ_eig * (Q : Mat3)ᵀ) ∧
    (∀ i : Fin 3,
      ((Q : Mat3)ᵀ * kirchhoffStress W F * (Q : Mat3)) i i = μ i * fderiv ℝ g μ (Pi.single i 1) ∧
      ((Q : Mat3)ᵀ * kirchhoffStress W F * (Q : Mat3)) i i =
        fderiv ℝ ghat (fun k ↦ Real.log (μ k)) (Pi.single i 1)) := by
  let B := leftCauchyGreenSym3 F
  let V := leftStretchOfSym3 B
  have hB : B ∈ SymPosDef3 := (leftCauchyGreenSym3_mem_symPosDef3_iff F).mpr hF
  have hV_coe : (V : Mat3) = (Q : Mat3) * Matrix.diagonal μ * (Q : Mat3)ᵀ := by
    rw [← hV_diag, ← coe_leftStretchOfSym3_leftCauchyGreenSym3]
  have hV_eq : V = conjDiagCLM Q μ := Subtype.ext <| by rw [coe_conjDiagCLM, hV_coe]
  have hBsq : sym3Sq V = B := sym3Sq_leftStretchOfSym3 hB
  have hWtildeB_V : DifferentiableAt ℝ WtildeB (sym3Sq V) := by rwa [hBsq]
  obtain ⟨hsq_diff, _⟩ := differentiableAt_sym3Sq V
  have hWtildeV_diff : DifferentiableAt ℝ WtildeV V :=
    ((hWtildeB_V.hasFDerivAt.comp V hsq_diff.hasFDerivAt).congr_of_eventuallyEq
      hWV).differentiableAt
  have hτ_eq : kirchhoffStress W F = (sym3Grad WtildeV V : Mat3) * (V : Mat3) := by
    rw [kirchhoffStress_def, spatial_cauchyStress_of_leftStretch hF hW hWtildeB hWtildeB_iso hWV,
      smul_smul, mul_inv_cancel₀ hF, one_smul, coe_leftStretchOfSym3_leftCauchyGreenSym3]
  have hG_offDiag : ∀ {r c : Fin 3}, r ≠ c →
      ((Q : Mat3)ᵀ * (sym3Grad WtildeV V : Mat3) * (Q : Mat3)) r c = 0 := fun hrc ↦
    sym3Grad_conj_diagonal_offDiag hWtildeB_iso hWV hWtildeV_diff hV_coe hrc
  have hQTQ := mem_orthogonalGroup_fin3_iff'.mp Q.2
  have hQQT := mem_orthogonalGroup_fin3_iff.mp Q.2
  have hQτQ : (Q : Mat3)ᵀ * kirchhoffStress W F * (Q : Mat3) =
      Matrix.diagonal (fun i ↦ μ i * fderiv ℝ g μ (Pi.single i 1)) := by
    have hVconj : (Q : Mat3)ᵀ * (V : Mat3) * (Q : Mat3) = Matrix.diagonal μ := by
      rw [hV_coe]; simp only [Matrix.mul_assoc]
      rw [hQTQ, Matrix.mul_one, ← Matrix.mul_assoc (Q : Mat3)ᵀ (Q : Mat3), hQTQ, Matrix.one_mul]
    have hmul : (Q : Mat3)ᵀ * ((sym3Grad WtildeV V : Mat3) * (V : Mat3)) * (Q : Mat3) =
        ((Q : Mat3)ᵀ * (sym3Grad WtildeV V : Mat3) * (Q : Mat3)) * Matrix.diagonal μ := by
      rw [← hVconj]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Q : Mat3) (Q : Mat3)ᵀ, hQQT, Matrix.one_mul]
    rw [hτ_eq, hmul]; ext i j; rw [Matrix.mul_diagonal]
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq,
        (principalStress_deriv_helpers hV_eq hWtildeV_diff hμ_pos hg_eq hghat_eq hghat_diff i).1,
        mul_comm]
    · rw [Matrix.diagonal_apply_ne _ hij, hG_offDiag hij, zero_mul]
  have hτ_diag : kirchhoffStress W F =
      (Q : Mat3) * Matrix.diagonal (fun i ↦ μ i * fderiv ℝ g μ (Pi.single i 1)) * (Q : Mat3)ᵀ :=
    calc kirchhoffStress W F
        = (Q : Mat3) * (Q : Mat3)ᵀ * kirchhoffStress W F * ((Q : Mat3) * (Q : Mat3)ᵀ) := by
            rw [hQQT, Matrix.one_mul, Matrix.mul_one]
      _ = (Q : Mat3) * ((Q : Mat3)ᵀ * kirchhoffStress W F * (Q : Mat3)) * (Q : Mat3)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQτQ]
  refine ⟨hτ_diag, fun i ↦ ?_⟩
  have hii : ((Q : Mat3)ᵀ * kirchhoffStress W F * (Q : Mat3)) i i =
      μ i * fderiv ℝ g μ (Pi.single i 1) := by rw [hQτQ, Matrix.diagonal_apply_eq]
  exact ⟨hii, hii.trans
    (principalStress_deriv_helpers hV_eq hWtildeV_diff hμ_pos hg_eq hghat_eq hghat_diff i).2⟩

/-- Determinant identity `det F = μ₀ μ₁ μ₂` for `F ∈ GL⁺(3)` with principal stretches `μ`. -/
theorem det_eq_prod_principalStretches {F : Mat3} {Q : Matrix.orthogonalGroup (Fin 3) ℝ}
    {μ : Fin 3 → ℝ} (hF : F ∈ GLPos3)
    (hV_diag : leftStretch F = (Q : Mat3) * Matrix.diagonal μ * (Q : Mat3)ᵀ) :
    F.det = μ 0 * μ 1 * μ 2 := by
  have hR_so := polarRotation_mem_specialOrthogonalGroup hF
  have hF_pol := eq_leftStretch_mul_polarRotation (glPos3_subset_gl3 hF)
  have hQQT_det : (Q : Mat3).det * (Q : Mat3)ᵀ.det = 1 := by
    rw [← Matrix.det_mul, mem_orthogonalGroup_fin3_iff.mp Q.2, Matrix.det_one]
  calc F.det
      = (leftStretch F).det * (polarRotation F).det := by
          conv_lhs => rw [hF_pol]; rw [Matrix.det_mul]
    _ = ((Q : Mat3) * Matrix.diagonal μ * (Q : Mat3)ᵀ).det * 1 := by
          rw [hV_diag, (Matrix.mem_specialOrthogonalGroup_iff.mp hR_so).2]
    _ = (Matrix.diagonal μ).det * ((Q : Mat3).det * (Q : Mat3)ᵀ.det) := by
          rw [mul_one, Matrix.det_mul, Matrix.det_mul]; ring
    _ = μ 0 * μ 1 * μ 2 := by rw [hQQT_det, mul_one, Matrix.det_diagonal, Fin.prod_univ_three]

/-- Principal Cauchy stress diagonalization `σ = Q diag(σ_i) Qᵀ` and formulas
`σ_i = (λ_1 λ_2 λ_3)⁻¹ λ_i ∂g/∂λ_i = (λ_j λ_k)⁻¹ ∂g/∂λ_i = (λ_1 λ_2 λ_3)⁻¹ ∂ĝ/∂(log λ_i)`
(`L2054–2055`). -/
theorem principalCauchyStress_eq_deriv {W : Mat3 → ℝ} {WtildeB WtildeV : Sym3 → ℝ}
    {g ghat : (Fin 3 → ℝ) → ℝ} {F : Mat3} {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {μ : Fin 3 → ℝ}
    (hF : F ∈ GLPos3) (hW : ∀ᶠ X in nhds F, W X = WtildeB (leftCauchyGreenSym3 X))
    (hWtildeB : DifferentiableAt ℝ WtildeB (leftCauchyGreenSym3 F))
    (hWtildeB_iso : IsIsotropicScalar WtildeB)
    (hWV : ∀ᶠ X in nhds (leftStretchOfSym3 (leftCauchyGreenSym3 F)), WtildeV X = WtildeB (sym3Sq X))
    (hμ_pos : ∀ k : Fin 3, 0 < μ k)
    (hV_diag : leftStretch F = (Q : Mat3) * Matrix.diagonal μ * (Q : Mat3)ᵀ)
    (hg_eq : ∀ᶠ v in nhds μ, WtildeV (conjSym3 (Q : Mat3) (diagSym3 v)) = g v)
    (hghat_eq : ∀ᶠ v in nhds μ, g v = ghat (fun k ↦ Real.log (v k)))
    (hghat_diff : DifferentiableAt ℝ ghat (fun k ↦ Real.log (μ k))) :
    (let σ_eig : Fin 3 → ℝ :=
       fun i ↦ (μ 0 * μ 1 * μ 2)⁻¹ * (μ i * fderiv ℝ g μ (Pi.single i 1))
     cauchyStress W F = (Q : Mat3) * Matrix.diagonal σ_eig * (Q : Mat3)ᵀ) ∧
    (∀ i : Fin 3,
      ((Q : Mat3)ᵀ * cauchyStress W F * (Q : Mat3)) i i =
        (μ 0 * μ 1 * μ 2)⁻¹ * (μ i * fderiv ℝ g μ (Pi.single i 1)) ∧
      ((Q : Mat3)ᵀ * cauchyStress W F * (Q : Mat3)) i i =
        (μ 0 * μ 1 * μ 2)⁻¹ * fderiv ℝ ghat (fun k ↦ Real.log (μ k)) (Pi.single i 1)) ∧
    (∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ((Q : Mat3)ᵀ * cauchyStress W F * (Q : Mat3)) i i =
        (μ j * μ k)⁻¹ * fderiv ℝ g μ (Pi.single i 1)) := by
  obtain ⟨hτ_diag, hτ_ii⟩ := principalKirchhoffStress_eq_deriv (glPos3_subset_gl3 hF) hW hWtildeB
    hWtildeB_iso hWV hμ_pos hV_diag hg_eq hghat_eq hghat_diff
  have hdet : F.det = μ 0 * μ 1 * μ 2 := det_eq_prod_principalStretches hF hV_diag
  have hσ_eq : cauchyStress W F = (F.det)⁻¹ • kirchhoffStress W F := by
    rw [kirchhoffStress_def, smul_smul, inv_mul_cancel₀ hF.ne', one_smul]
  have hσ_diag : cauchyStress W F = (Q : Mat3) *
      Matrix.diagonal (fun i ↦ (μ 0 * μ 1 * μ 2)⁻¹ * (μ i * fderiv ℝ g μ (Pi.single i 1))) *
      (Q : Mat3)ᵀ := by
    rw [hσ_eq, hdet, hτ_diag, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl
  refine ⟨hσ_diag, fun i ↦ ?_, fun {i j k} hij hik hjk ↦ ?_⟩
  · have hconj : (Q : Mat3)ᵀ * cauchyStress W F * (Q : Mat3) =
        (F.det)⁻¹ • ((Q : Mat3)ᵀ * kirchhoffStress W F * (Q : Mat3)) := by
      rw [hσ_eq, Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj, Matrix.smul_apply, smul_eq_mul, hdet]
    exact ⟨congrArg ((μ 0 * μ 1 * μ 2)⁻¹ * ·) (hτ_ii i).1,
      congrArg ((μ 0 * μ 1 * μ 2)⁻¹ * ·) (hτ_ii i).2⟩
  · have hconj : (Q : Mat3)ᵀ * cauchyStress W F * (Q : Mat3) =
        (F.det)⁻¹ • ((Q : Mat3)ᵀ * kirchhoffStress W F * (Q : Mat3)) := by
      rw [hσ_eq, Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj, Matrix.smul_apply, smul_eq_mul, (hτ_ii i).1, hdet]
    have hprod : μ 0 * μ 1 * μ 2 = μ i * (μ j * μ k) := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
    have hsc : (μ i * (μ j * μ k))⁻¹ * (μ i * fderiv ℝ g μ (Pi.single i 1)) =
        (μ j * μ k)⁻¹ * fderiv ℝ g μ (Pi.single i 1) := by field_simp [(hμ_pos i).ne']
    rw [hprod, hsc]

/-! ### Appendix A Material Derivative Calculus (`\eqref{eqmat02}`–`\eqref{eqmat05}`, `yfig2`) -/

/-- Eulerian and referential `B`-chain-rule representations of the material time derivative of a
spatial Cauchy stress field `σ(ξ, t) = Sigma(F(x, t) F(x, t)ᵀ)` (`\eqref{eqmat02}`–
`\eqref{eqmat03}`, `pos_cor_1_2509.tex:1940–1960`). -/
theorem materialTimeDeriv_spatialStress_eq_fderiv_leftCauchyGreen
    {Sigma : Sym3 → Sym3} {σ : EuclideanSpace ℝ (Fin 3) → ℝ → Sym3}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {x v_xt : EuclideanSpace ℝ (Fin 3)} {F' : Mat3} {t : ℝ}
    (hσ_diff : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (σ p.2 p.1 : Mat3))
      (t, φ x t))
    (hφ_vel : HasDerivAt (φ x) v_xt t)
    (hσ_lag : ∀ᶠ s in nhds t,
      Continuum.timeLagrangianField (fun ξ r ↦ (σ ξ r : Mat3)) φ x s =
        (Sigma (leftCauchyGreenSym3 (Matrix.deformationMatrix (fun y ↦ φ y s) x)) : Mat3))
    (hF : HasDerivAt (fun s ↦ Matrix.deformationMatrix (fun y ↦ φ y s) x) F' t)
    (hdet : (Matrix.deformationMatrix (fun y ↦ φ y t) x).det ≠ 0)
    (hSigma : DifferentiableAt ℝ Sigma
      (leftCauchyGreenSym3 (Matrix.deformationMatrix (fun y ↦ φ y t) x))) :
    let F : ℝ → Mat3 := fun s ↦ Matrix.deformationMatrix (fun y ↦ φ y s) x
    materialTimeDeriv (fun ξ r ↦ (σ ξ r : Mat3)) φ x t =
      fderiv ℝ (fun ξ ↦ (σ ξ t : Mat3)) (φ x t) v_xt + deriv (fun s ↦ (σ (φ x t) s : Mat3)) t ∧
    materialTimeDeriv (fun ξ r ↦ (σ ξ r : Mat3)) φ x t =
      (fderiv ℝ Sigma (leftCauchyGreenSym3 (F t))
        (symPartSym3 (F' * (F t)ᵀ + F t * F'ᵀ)) : Mat3) ∧
    materialTimeDeriv (fun ξ r ↦ (σ ξ r : Mat3)) φ x t =
      (fderiv ℝ Sigma (leftCauchyGreenSym3 (F t))
        (symPartSym3 (velocityGradient F t * leftCauchyGreen (F t) +
          leftCauchyGreen (F t) * (velocityGradient F t)ᵀ)) : Mat3) := by
  intro F
  have h1 : materialTimeDeriv (fun ξ r ↦ (σ ξ r : Mat3)) φ x t =
      fderiv ℝ (fun ξ ↦ (σ ξ t : Mat3)) (φ x t) v_xt +
        deriv (fun s ↦ (σ (φ x t) s : Mat3)) t :=
    materialTimeDeriv_eq_fderiv_add_deriv hσ_diff hφ_vel
  obtain ⟨hBd_diff, hBd_fderiv⟩ := differentiableAt_leftCauchyGreenSym3 (F t)
  have hB_sym3 : HasDerivAt (fun s ↦ leftCauchyGreenSym3 (F s))
      (symPartSym3 (F' * (F t)ᵀ + F t * F'ᵀ)) t :=
    (hBd_diff.hasFDerivAt.comp_hasDerivAt t hF).congr_deriv
      ((hBd_fderiv F').trans (congrArg symPartSym3 (add_comm _ _)))
  have h2 : materialTimeDeriv (fun ξ r ↦ (σ ξ r : Mat3)) φ x t =
      (fderiv ℝ Sigma (leftCauchyGreenSym3 (F t))
        (symPartSym3 (F' * (F t)ᵀ + F t * F'ᵀ)) : Mat3) := by
    rw [materialTimeDeriv_apply]
    have hd := (sym3SubtypeCLM.hasFDerivAt.comp_hasDerivAt t
      (hSigma.hasFDerivAt.comp_hasDerivAt t hB_sym3)).congr_of_eventuallyEq hσ_lag
    exact hd.deriv
  have hLF : velocityGradient F t * F t = F' := by
    have hFd : deriv F t = F' := hF.deriv
    rw [velocityGradient_apply, hFd, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
  have hLB : velocityGradient F t * leftCauchyGreen (F t) +
      leftCauchyGreen (F t) * (velocityGradient F t)ᵀ = F' * (F t)ᵀ + F t * F'ᵀ := by
    rw [leftCauchyGreen_apply, ← Matrix.mul_assoc (velocityGradient F t), hLF,
      Matrix.mul_assoc (F t), ← Matrix.transpose_mul, hLF]
  refine ⟨h1, h2, ?_⟩
  rw [h2, hLB]

/-- Back-rotated ("Lie-type") representation of an objective corotational derivative of a
Lagrangian stress field (`\eqref{eqmat04}`–`\eqref{eqmat05}`, `pos_cor_1_2509.tex:1962–1973`). -/
theorem corotationalRate_lagrangianStress_eq_backRotated
    {σ : EuclideanSpace ℝ (Fin 3) → ℝ → Mat3}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {Q : ℝ → Mat3} {Q' σ' : Mat3} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hQ : HasDerivAt Q Q' t) (hQ_orth : ∀ᶠ s in nhds t, Q s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hσ : HasDerivAt (fun s ↦ Continuum.timeLagrangianField σ φ x s) σ' t) :
    let Ω : ℝ → Mat3 := fun s ↦ deriv Q s * (Q s)ᵀ
    let σL : ℝ → Mat3 := fun s ↦ Continuum.timeLagrangianField σ φ x s
    corotationalRate Ω σL t = Q t * deriv (fun s ↦ (Q s)ᵀ * σL s * Q s) t * (Q t)ᵀ ∧
    corotationalRate Ω σL t =
      Q t * (deriv (fun s ↦ (Q s)ᵀ) t * σL t * Q t + (Q t)ᵀ * σ' * Q t +
        (Q t)ᵀ * σL t * deriv Q t) * (Q t)ᵀ := by
  intro Ω σL
  obtain ⟨hback, _⟩ := backRotated_corotationalStep_of_eventually_orthogonal hQ hσ hQ_orth
  have hQd : deriv Q t = Q' := hQ.deriv
  have hσd : deriv σL t = σ' := hσ.deriv
  have hΩt : Ω t = Q' * (Q t)ᵀ := by dsimp only [Ω]; rw [hQd]
  have h1 : corotationalRate Ω σL t = Q t * deriv (fun s ↦ (Q s)ᵀ * σL s * Q s) t * (Q t)ᵀ := by
    rw [corotationalRate_eq_corotationalStep, hΩt, hσd]; exact hback.symm
  have hrot : deriv (fun s ↦ (Q s)ᵀ * σL s * Q s) t =
      deriv (fun s ↦ (Q s)ᵀ) t * σL t * Q t + (Q t)ᵀ * σ' * Q t +
        (Q t)ᵀ * σL t * deriv Q t := by
    have hT := hasDerivAt_mat3_transpose hQ
    have hTd : deriv (fun s ↦ (Q s)ᵀ) t = Q'ᵀ := hT.deriv
    have hprod : HasDerivAt (fun s ↦ (Q s)ᵀ * σL s * Q s)
        ((Q'ᵀ * σL t + (Q t)ᵀ * σ') * Q t + (Q t)ᵀ * σL t * Q') t :=
      ((hT.mul hσ).mul hQ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hprodd : deriv (fun s ↦ (Q s)ᵀ * σL s * Q s) t =
        (Q'ᵀ * σL t + (Q t)ᵀ * σ') * Q t + (Q t)ᵀ * σL t * Q' := hprod.deriv
    rw [hprodd, hTd, hQd, Matrix.add_mul]
  exact ⟨h1, by rw [h1, hrot]⟩

/-- Specialization of `corotationalRate_lagrangianStress_eq_backRotated` to the Green–Naghdi
polar-rotation frame `R(x, t)` (`pos_cor_1_2509.tex:1978–1982`). -/
theorem greenNaghdiRate_lagrangianStress_eq_backRotated
    {σ : EuclideanSpace ℝ (Fin 3) → ℝ → Mat3}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {F : ℝ → Mat3} {R' σ' : Mat3} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hF_det : ∀ᶠ s in nhds t, (F s).det ≠ 0)
    (hR : HasDerivAt (fun s ↦ polarRotation (F s)) R' t)
    (hσ : HasDerivAt (fun s ↦ Continuum.timeLagrangianField σ φ x s) σ' t) :
    let R : ℝ → Mat3 := fun s ↦ polarRotation (F s)
    let ΩGN : ℝ → Mat3 := fun s ↦ deriv R s * (R s)ᵀ
    let σL : ℝ → Mat3 := fun s ↦ Continuum.timeLagrangianField σ φ x s
    corotationalRate ΩGN σL t = R t * deriv (fun s ↦ (R s)ᵀ * σL s * R s) t * (R t)ᵀ :=
  (corotationalRate_lagrangianStress_eq_backRotated hR
    (hF_det.mono fun _ hs ↦ polarRotation_mem_orthogonalGroup hs) hσ).1

/-- Pushforward of the tangent vector `γ'(0)` along the spatial curve `s ↦ φ(γ(s), t₀)` at
`γ(0) = x` (`Figure yfig2`, `pos_cor_1_2509.tex:1986–2009`). -/
theorem hasDerivAt_curve_pushforward_yfig2
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {x γ₀' : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hγ0 : γ 0 = x) (hγ : HasDerivAt γ γ₀' 0)
    (hφ : DifferentiableAt ℝ (fun y ↦ φ y t₀) x) :
    HasDerivAt (fun s ↦ φ (γ s) t₀)
      ((Matrix.deformationMatrix (fun y ↦ φ y t₀) x).toEuclideanLin γ₀') 0 := by
  have hφ' : HasFDerivAt (fun y ↦ φ y t₀) (fderiv ℝ (fun y ↦ φ y t₀) x) (γ 0) := by
    rw [hγ0]; exact hφ.hasFDerivAt
  rw [Matrix.deformationMatrix_mulVec (fun y ↦ φ y t₀) x γ₀']
  exact hφ'.comp_hasDerivAt 0 hγ

end Papers.arxiv_2409_19707
