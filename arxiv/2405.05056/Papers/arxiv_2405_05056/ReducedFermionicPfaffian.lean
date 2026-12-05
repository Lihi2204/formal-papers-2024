module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.EquilibriumDefs
public import Papers.arxiv_2405_05056.ReducedFermionicBasis

import Mathlib.Data.Fintype.Sigma
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Reduced Fermionic Pfaffian, Weyl Eigenvalue Reduction, and Dyson Shift

This module formalizes the reduced real Berezin–Pfaffian integral `reducedBerezinIntegral`,
the determinant witness `det(Γ D) = det D`, the spectral pairing eigenbasis `realPairEigenbasis`,
the `2 × 2` and `4 × 4` block-diagonalization proving `eq:reduced_fermionic_action` for any
orthonormal `ℝ`-basis of `realFermionSubspace N`, the Weyl integration reduction
`eq:fermionic_eigenvalue_model` to `eigenvalueWeight`, and the massless Dyson exponent shift
`β ↦ β + β_2` from Section 2.3 of Khalkhali, Pagliaroli, and Verhoeven, *Large N limit of fuzzy
geometries coupled to fermions* (`arXiv:2405.05056`). All results are proved under standard Lean
axioms.

## Source correspondence

* Section 2.3 (`subsec:fermionic_model`, lines 350–375): reduced Berezin–Pfaffian evaluation
  `eq:reduced_fermionic_action`, Weyl eigenvalue model reduction `eq:fermionic_eigenvalue_model`,
  and the massless `m = 0` Dyson shift `β ↦ β + β_2`.
-/

public section
noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate ContinuousLinearMap InnerProductSpace Matrix

namespace Papers.arxiv_2405_05056

section ReducedFermionicPfaffian

/-- Reduced real Grassmann/Berezin Gaussian integral
`∫_{F_N^ℝ} exp(-½ ⟨J ψ, Γ D ψ⟩) dψ` on `realFermionSubspace N` (dimension `2 N^2`). -/
def reducedBerezinIntegral {n : ℕ} (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (m : ℝ) (b : Module.Basis (Fin (2 * n)) ℝ (realFermionSubspace N)) : ℝ :=
  b.topIntegral
    (ExteriorAlgebra.truncExp n
      (algebraMap ℚ ℝ (-1 / 2) •
        ExteriorAlgebra.pairBilinElement b (reducedFermionicMatrix N hH m b)))

/-- Definitional expansion of `reducedBerezinIntegral`. -/
theorem reducedBerezinIntegral_def {n : ℕ} (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (b : Module.Basis (Fin (2 * n)) ℝ (realFermionSubspace N)) :
    reducedBerezinIntegral N hH m b =
      b.topIntegral
        (ExteriorAlgebra.truncExp n
          (algebraMap ℚ ℝ (-1 / 2) •
            ExteriorAlgebra.pairBilinElement b (reducedFermionicMatrix N hH m b))) := by rfl

/-- Exact Pfaffian evaluation of `reducedBerezinIntegral`:
`∫ exp(-½ ⟨J ψ, Γ D ψ⟩) dψ = Pf(-reducedFermionicMatrix N hH m b)`, and its square equals
`det(reducedFermionicMatrix N hH m b)`. -/
theorem reducedBerezinIntegral_eq_pfaffian {n : ℕ} (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (b : Module.Basis (Fin (2 * n)) ℝ (realFermionSubspace N)) :
    reducedBerezinIntegral N hH m b = (isAlternating_reducedFermionicMatrix N hH m b).neg.pfaffian ∧
      (reducedBerezinIntegral N hH m b) ^ 2 = (reducedFermionicMatrix N hH m b).det := by
  have hpf := ExteriorAlgebra.topIntegral_truncExp_neg_half_pairBilin_eq_pfaffian_neg
    b (isAlternating_reducedFermionicMatrix N hH m b) le_rfl
  refine ⟨hpf, ?_⟩
  rw [reducedBerezinIntegral_def, hpf,
    (isAlternating_reducedFermionicMatrix N hH m b).neg.pfaffian_sq_eq_det,
    Matrix.det_neg, Fintype.card_fin,
    show (-1 : ℝ) ^ (2 * n) = 1 from Even.neg_one_pow (even_two_mul n), one_mul]

/-- Diagonal-spectrum `2 × 2` determinant witness verifying `det(Γ D) = det D` on
`M_N(ℂ) ⊗ ℂ²` for `eq:reduced_fermionic_action`. -/
theorem det_massiveGrading_mul_massiveDiracOp (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) :
    LinearMap.det ((massiveGrading N * massiveDiracOp N H m).toLinearMap) =
      ∏ i : Fin N, ∏ j : Fin N,
        ((m ^ 2 + (hH.eigenvalues i - hH.eigenvalues j) ^ 2 : ℝ) : ℂ) := by
  have hdet_comp : LinearMap.det ((massiveGrading N * massiveDiracOp N H m).toLinearMap) =
      LinearMap.det (massiveGrading N).toLinearMap *
        LinearMap.det (massiveDiracOp N H m).toLinearMap := by
    change LinearMap.det ((massiveGrading N).toLinearMap.comp
      (massiveDiracOp N H m).toLinearMap) = _
    exact LinearMap.det_comp _ _
  have hΓ_det : LinearMap.det (massiveGrading N).toLinearMap = (-1 : ℂ) ^ (N ^ 2) := by
    have hdiag : ∀ p : (Fin N × Fin N) × Fin 2,
        massiveGrading N
            (diagSpinorBasis (fun _ ↦ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis) p) =
          (if p.2 = 0 then (1 : ℂ) else -1) •
            diagSpinorBasis (fun _ ↦ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis) p := fun p ↦ by
      rw [diagSpinorBasis_apply, massiveGrading_matTensor]
      have hpauli : ∀ t : Fin 2,
          pauliSigma3CLM ((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis t) =
            (if t = 0 then (1 : ℂ) else -1) • (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis t :=
        fun t ↦ by
          ext k; rw [pauliSigma3CLM_def]
          change (toE2CLM pauliSigma3 _).ofLp k = _; rw [toE2CLM_apply_coord]
          fin_cases t <;> fin_cases k <;> simp [pauliSigma3_eq, EuclideanSpace.basisFun_apply]
      rw [hpauli, matTensor_smul_right]
    rw [det_of_diagonal_basis
        (diagSpinorBasis fun _ ↦ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis) _ _ hdiag,
      Fintype.prod_prod_type]
    simp [Fin.prod_univ_two, Finset.prod_const, Fintype.card_fin, ← sq]
  rw [hdet_comp, hΓ_det, det_massiveDiracOp N hH m, ← mul_assoc, ← mul_pow]
  norm_num

private theorem matTensorConj_matUnitaryConj {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (X : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :
    matTensorConj N pauliRealConj
        (matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U X) =
      matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U
        (matTensorConj N pauliRealConj X) := by
  conv_lhs => rw [matrix_eq_sum_matTensor_single X]
  conv_rhs => rw [matrix_eq_sum_matTensor_single X]
  simp only [map_sum, matUnitaryConjLinearEquiv_matTensor, matTensorConj_matTensor,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem inner_matUnitaryConj {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (X Y : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :
    ⟪matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U X,
      matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U Y⟫_ℂ = ⟪X, Y⟫_ℂ := by
  let L1 := matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) (U : Matrix (Fin N) (Fin N) ℂ)
  let R1 := matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) (U : Matrix (Fin N) (Fin N) ℂ)ᴴ
  let L2 := matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) (U : Matrix (Fin N) (Fin N) ℂ)ᴴ
  let R2 := matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) (U : Matrix (Fin N) (Fin N) ℂ)
  have h2 : (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hadj : ContinuousLinearMap.adjoint (L1 * R1) = L2 * R2 := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def]
    simp only [L1, R1, L2, R2, adjoint_matLeftMulCLM, adjoint_matRightMulCLM,
      Matrix.conjTranspose_conjTranspose]
    exact (commute_matLeftMulCLM_matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) _ _).symm.eq
  have hcancel := matLeftRight_mul_cancel (EuclideanSpace ℂ (Fin 2)) h2
  rw [matUnitaryConjLinearEquiv_apply, matUnitaryConjLinearEquiv_apply]
  change ⟪(L1 * R1) X, (L1 * R1) Y⟫_ℂ = ⟪X, Y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  change ⟪X, ((L2 * R2) * (L1 * R1)) Y⟫_ℂ = ⟪X, Y⟫_ℂ
  rw [hcancel]; rfl

private theorem massiveGrading_matUnitaryConj {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (X : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2))) :
    massiveGrading N (matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U X) =
      matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U (massiveGrading N X) := by
  rw [massiveGrading_def, matUnitaryConjLinearEquiv_apply, matUnitaryConjLinearEquiv_apply]
  have hcomm : Commute (entrywiseCLM N pauliSigma3CLM)
      (matLeftMulCLM N (EuclideanSpace ℂ (Fin 2)) (U : Matrix (Fin N) (Fin N) ℂ) *
        matRightMulCLM N (EuclideanSpace ℂ (Fin 2)) (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) :=
    (commute_entrywiseCLM_matLeftMulCLM N pauliSigma3CLM _).mul_right
      (commute_entrywiseCLM_matRightMulCLM N pauliSigma3CLM _)
  exact congrArg (· X) hcomm.eq

private def matUnitaryConjRealEquiv (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    realFermionSubspace N ≃ₗ[ℝ] realFermionSubspace N :=
  LinearEquiv.ofLinearMap
    { toFun := fun ψ ↦
        ⟨matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U ψ.1, by
          rw [mem_realFermionSubspace_iff, matTensorConj_matUnitaryConj,
            (mem_realFermionSubspace_iff N ψ.1).mp ψ.2]⟩
      map_add' := fun ψ₁ ψ₂ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r ψ ↦ Subtype.ext (by
        change matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U ((r : ℂ) • ψ.1) =
          (r : ℂ) • matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U ψ.1
        exact map_smul _ _ _) }
    { toFun := fun ψ ↦
        ⟨(matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U).symm ψ.1, by
          rw [mem_realFermionSubspace_iff]
          apply (matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U).injective
          rw [← matTensorConj_matUnitaryConj, LinearEquiv.apply_symm_apply,
            (mem_realFermionSubspace_iff N ψ.1).mp ψ.2]⟩
      map_add' := fun ψ₁ ψ₂ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r ψ ↦ Subtype.ext (by
        change (matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U).symm ((r : ℂ) • ψ.1) =
          (r : ℂ) • (matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U).symm ψ.1
        exact map_smul _ _ _) }
    (LinearMap.ext fun ψ ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ _))
    (LinearMap.ext fun ψ ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ _))

/-- Spectral pairing `ℝ`-basis of `realFermionSubspace N` diagonalizing `H` into `N` `2 × 2`
diagonal blocks and `N(N - 1)/2` `4 × 4` off-diagonal blocks. -/
def realPairEigenbasis {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    Module.Basis (Fin (2 * N ^ 2)) ℝ (realFermionSubspace N) :=
  (stdRealFermionBasis N).map (matUnitaryConjRealEquiv N hH.eigenvectorUnitary)

/-- Orthonormality of `realPairEigenbasis hH` with respect to `Re ⟪·, ·⟫_ℂ`. -/
theorem realPairEigenbasis_orthonormal {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (i j : Fin (2 * N ^ 2)) :
    (⟪(realPairEigenbasis hH i).1, (realPairEigenbasis hH j).1⟫_ℂ).re =
      if i = j then 1 else 0 := by
  change (⟪matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) hH.eigenvectorUnitary
      (stdRealFermionBasis N i).1,
    matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) hH.eigenvectorUnitary
      (stdRealFermionBasis N j).1⟫_ℂ).re = _
  rw [inner_matUnitaryConj, stdRealFermionBasis_orthonormal]

private theorem reducedFermionicForm_matUnitaryConj {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) (ψ₁ ψ₂ : realFermionSubspace N) :
    reducedFermionicForm N hH m (matUnitaryConjRealEquiv N hH.eigenvectorUnitary ψ₁)
        (matUnitaryConjRealEquiv N hH.eigenvectorUnitary ψ₂) =
      reducedFermionicForm N (ProbabilityTheory.isHermitian_diagReal hH.eigenvalues) m ψ₁ ψ₂ := by
  let U := hH.eigenvectorUnitary
  let Φ := matUnitaryConjLinearEquiv (EuclideanSpace ℂ (Fin 2)) U
  have hD : massiveDiracOp N H m (Φ ψ₂.1) =
      Φ (massiveDiracOp N (ProbabilityTheory.diagReal hH.eigenvalues) m ψ₂.1) := by
    have hconj := congrArg (fun L : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)) ↦ L (Φ ψ₂.1))
      (massiveDiracOp_conj_unitary N U (ProbabilityTheory.diagReal hH.eigenvalues) m)
    rw [← spectral_eq_conj_diagReal hH] at hconj
    simpa [Φ, LinearEquiv.conj_apply] using hconj
  rw [reducedFermionicForm_apply, reducedFermionicForm_apply,
    (mem_realFermionSubspace_iff N _).mp (matUnitaryConjRealEquiv N U ψ₁).2,
    (mem_realFermionSubspace_iff N ψ₁.1).mp ψ₁.2]
  change (⟪Φ ψ₁.1, massiveGrading N (massiveDiracOp N H m (Φ ψ₂.1))⟫_ℂ).re = _
  rw [hD, massiveGrading_matUnitaryConj, inner_matUnitaryConj]

private theorem massiveGrading_massiveDiracOp_diag_eval (N : ℕ) (lam : Fin N → ℝ) (m : ℝ)
    (i : Fin N) :
    massiveGrading N (massiveDiracOp N (ProbabilityTheory.diagReal lam) m
        (diagRealSpinor N i 0).1) =
      (-m : ℂ) • (diagRealSpinor N i 1).1 ∧
    massiveGrading N (massiveDiracOp N (ProbabilityTheory.diagReal lam) m
        (diagRealSpinor N i 1).1) =
      (m : ℂ) • (diagRealSpinor N i 0).1 := by
  have hneg_mt : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin 2)),
      matTensor A (-v) = -matTensor A v := fun A v ↦ by ext r c; simp
  refine ⟨?_, ?_⟩
  · rw [diagRealSpinor_coe, diagRealSpinor_coe, massiveDiracOp_matTensor,
      fuzzyDiracOp_diagReal_stdBasis, sub_self, Complex.ofReal_zero, zero_smul,
      matTensor_zero_left, zero_add, map_smul, massiveGrading_matTensor]
    simp [pauliSigma32_realSpinors.1, hneg_mt]
  · rw [diagRealSpinor_coe, diagRealSpinor_coe, massiveDiracOp_matTensor,
      fuzzyDiracOp_diagReal_stdBasis, sub_self, Complex.ofReal_zero, zero_smul,
      matTensor_zero_left, zero_add, map_smul, massiveGrading_matTensor]
    simp [pauliSigma32_realSpinors.2.1]

private theorem massiveGrading_massiveDiracOp_offDiag_eval (N : ℕ) (lam : Fin N → ℝ) (m : ℝ)
    (p : UpperPair N) :
    let δ : ℝ := lam p.1.1 - lam p.1.2
    massiveGrading N (massiveDiracOp N (ProbabilityTheory.diagReal lam) m
        (offDiagRealSpinor N p 0).1) =
      (-m : ℂ) • (offDiagRealSpinor N p 1).1 + (-δ : ℂ) • (offDiagRealSpinor N p 3).1 ∧
    massiveGrading N (massiveDiracOp N (ProbabilityTheory.diagReal lam) m
        (offDiagRealSpinor N p 1).1) =
      (m : ℂ) • (offDiagRealSpinor N p 0).1 + (δ : ℂ) • (offDiagRealSpinor N p 2).1 ∧
    massiveGrading N (massiveDiracOp N (ProbabilityTheory.diagReal lam) m
        (offDiagRealSpinor N p 2).1) =
      (-δ : ℂ) • (offDiagRealSpinor N p 1).1 + (m : ℂ) • (offDiagRealSpinor N p 3).1 ∧
    massiveGrading N (massiveDiracOp N (ProbabilityTheory.diagReal lam) m
        (offDiagRealSpinor N p 3).1) =
      (δ : ℂ) • (offDiagRealSpinor N p 0).1 + (-m : ℂ) • (offDiagRealSpinor N p 2).1 := by
  intro δ
  have hneg_mt : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin 2)),
      matTensor A (-v) = -matTensor A v := fun A v ↦ by ext r c; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [offDiagRealSpinor_coe_zero, offDiagRealSpinor_coe_one, offDiagRealSpinor_coe_three,
      massiveDiracOp_matTensor, fuzzyDiracOp_diagReal_symMatUnit, map_add, map_smul,
      massiveGrading_matTensor, massiveGrading_matTensor, pauliSigma31_realSpinors.1,
      pauliSigma32_realSpinors.1, matTensor_smul_left, ← matTensor_smul_right]
    simp only [δ, neg_smul, smul_neg, matTensor_smul_right, hneg_mt]
    rw [add_comm]
  · rw [offDiagRealSpinor_coe_one, offDiagRealSpinor_coe_zero, offDiagRealSpinor_coe_two,
      massiveDiracOp_matTensor, fuzzyDiracOp_diagReal_symMatUnit, map_add, map_smul,
      massiveGrading_matTensor, massiveGrading_matTensor, pauliSigma31_realSpinors.2.1,
      pauliSigma32_realSpinors.2.1, matTensor_smul_left, ← matTensor_smul_right]
    simp only [matTensor_smul_right]
    rw [add_comm]
  · rw [offDiagRealSpinor_coe_two, offDiagRealSpinor_coe_one, offDiagRealSpinor_coe_three,
      massiveDiracOp_matTensor, fuzzyDiracOp_diagReal_skewMatUnit, map_add, map_smul,
      massiveGrading_matTensor, massiveGrading_matTensor, pauliSigma31_realSpinors.2.2.1,
      pauliSigma32_realSpinors.2.2.1, matTensor_smul_left, ← matTensor_smul_right]
    simp only [δ, neg_smul, smul_neg, matTensor_smul_right, hneg_mt]
  · rw [offDiagRealSpinor_coe_three, offDiagRealSpinor_coe_zero, offDiagRealSpinor_coe_two,
      massiveDiracOp_matTensor, fuzzyDiracOp_diagReal_skewMatUnit, map_add, map_smul,
      massiveGrading_matTensor, massiveGrading_matTensor, pauliSigma31_realSpinors.2.2.2,
      pauliSigma32_realSpinors.2.2.2, matTensor_smul_left, ← matTensor_smul_right]
    simp only [neg_smul, smul_neg, matTensor_smul_right, hneg_mt]

private abbrev RealBlockIdx (N : ℕ) := Fin N ⊕ UpperPair N

private abbrev RealBlockFiber {N : ℕ} : RealBlockIdx N → Type
  | .inl _ => Fin 2
  | .inr _ => Fin 4

private instance instFintypeRealBlockFiber {N : ℕ} (k : RealBlockIdx N) :
    Fintype (RealBlockFiber k) :=
  match k with
  | .inl _ => inferInstanceAs (Fintype (Fin 2))
  | .inr _ => inferInstanceAs (Fintype (Fin 4))

private def realBlockSigmaEquiv (N : ℕ) :
    (Σ k : RealBlockIdx N, RealBlockFiber k) ≃ RealPairIdx N where
  toFun
    | ⟨.inl i, s⟩ => .inl (i, s)
    | ⟨.inr p, t⟩ => .inr (p, t)
  invFun
    | .inl (i, s) => ⟨.inl i, s⟩
    | .inr (p, t) => ⟨.inr p, t⟩
  left_inv q := by rcases q with ⟨i | p, x⟩ <;> rfl
  right_inv q := by rcases q with ⟨i, s⟩ | ⟨p, t⟩ <;> rfl

private def diagBlockMat2 (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, m; -m, 0]

private def offDiagBlockMat4 (m δ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, m, 0, δ; -m, 0, -δ, 0; 0, δ, 0, -m; -δ, 0, m, 0]

private theorem det_diagBlockMat2 (m : ℝ) : (diagBlockMat2 m).det = m ^ 2 := by
  simp [diagBlockMat2, Matrix.det_fin_two]; ring

private theorem det_offDiagBlockMat4 (m δ : ℝ) :
    (offDiagBlockMat4 m δ).det = (m ^ 2 + δ ^ 2) ^ 2 := by
  let A4 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := offDiagBlockMat4 m δ
  have hA : A4.IsAlternating := by
    rw [Matrix.isAlternating_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> simp [A4, offDiagBlockMat4]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [A4, offDiagBlockMat4]
  have hpf : hA.pfaffian = -(m ^ 2 + δ ^ 2) := by
    rw [hA.pfaffian_two]; simp [A4, offDiagBlockMat4]; ring
  rw [← hA.pfaffian_sq_eq_det, hpf, neg_sq]

private def blockDiagMatrix (N : ℕ) (lam : Fin N → ℝ) (m : ℝ) :
    ∀ k : RealBlockIdx N, Matrix (RealBlockFiber k) (RealBlockFiber k) ℝ
  | .inl _ => diagBlockMat2 m
  | .inr p => offDiagBlockMat4 m (lam p.1.1 - lam p.1.2)

private theorem reducedFermionicMatrix_diagReal_det (N : ℕ) (lam : Fin N → ℝ) (m : ℝ) :
    (reducedFermionicMatrix N (ProbabilityTheory.isHermitian_diagReal lam) m
        (stdRealFermionBasis N)).det =
      m ^ (2 * N) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (m ^ 2 + (lam p.1 - lam p.2) ^ 2)) ^ 2 := by
  classical
  let e : (Σ k : RealBlockIdx N, RealBlockFiber k) ≃ Fin (2 * N ^ 2) :=
    (realBlockSigmaEquiv N).trans (realPairEquiv N)
  have hσ_inl : ∀ i s, realBlockSigmaEquiv N ⟨.inl i, s⟩ = .inl (i, s) := fun _ _ ↦ rfl
  have hσ_inr : ∀ p t, realBlockSigmaEquiv N ⟨.inr p, t⟩ = .inr (p, t) := fun _ _ ↦ rfl
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by omega
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x ↦ by omega
  have hre_re : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := Complex.re_ofReal_mul
  have hre_neg : ∀ (r : ℝ) (z : ℂ), (-(r : ℂ) * z).re = -r * z.re := fun r z ↦ by
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, neg_mul]
  have hmat :
      Matrix.reindex e.symm e.symm
          (reducedFermionicMatrix N (ProbabilityTheory.isHermitian_diagReal lam) m
            (stdRealFermionBasis N)) =
        Matrix.blockDiagonal' (blockDiagMatrix N lam m) := by
    ext q₁ q₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      reducedFermionicMatrix_apply, stdRealFermionBasis_apply, Equiv.symm_apply_apply,
      Matrix.blockDiagonal'_apply, e, Equiv.trans_apply]
    rw [reducedFermionicForm_apply, (mem_realFermionSubspace_iff N _).mp (stdRealVec N _).2]
    rcases q₁ with ⟨i₁ | p₁, r₁⟩ <;> rcases q₂ with ⟨i₂ | p₂, r₂⟩
    · have heval := massiveGrading_massiveDiracOp_diag_eval N lam m i₂
      have hii : ∀ (a : ℝ) (s : Fin 2),
          a * (⟪(stdRealVec N (.inl (i₁, r₁))).1, (diagRealSpinor N i₂ s).1⟫_ℂ).re =
            if i₁ = i₂ then (if r₁ = s then a else 0) else 0 := fun a s ↦ by
        rw [← stdRealVec_inl, real_inner_stdRealVec]
        by_cases hi : i₁ = i₂ <;> simp [hi]
      rw [hσ_inl, hσ_inl]
      rcases hfin2 r₂ with hr₂ | hr₂ <;> (
        rw [hr₂]
        first | rw [stdRealVec_inl N i₂ 0, heval.1] | rw [stdRealVec_inl N i₂ 1, heval.2]
        rw [inner_smul_right]; repeat (first | rw [hre_neg] | rw [hre_re])
        rw [hii]
        by_cases hi : i₁ = i₂
        · subst hi; simp only [↓reduceDIte, cast_eq, blockDiagMatrix]
          rcases hfin2 r₁ with hr₁ | hr₁ <;> rw [hr₁] <;> simp [diagBlockMat2]
        · simp [hi])
    · have heval := massiveGrading_massiveDiracOp_offDiag_eval N lam m p₂
      have hio : ∀ (s : Fin 4),
          (⟪(stdRealVec N (.inl (i₁, r₁))).1, (offDiagRealSpinor N p₂ s).1⟫_ℂ).re = 0 :=
        fun s ↦ by rw [← stdRealVec_inr, real_inner_stdRealVec]; simp
      rw [hσ_inl, hσ_inr]
      simp only [reduceCtorEq, ↓reduceDIte]
      rcases hfin4 r₂ with hr₂ | hr₂ | hr₂ | hr₂ <;> (
        rw [hr₂, stdRealVec_inr]
        first | rw [heval.1] | rw [heval.2.1] | rw [heval.2.2.1] | rw [heval.2.2.2]
        rw [inner_add_right, Complex.add_re, inner_smul_right, inner_smul_right]
        repeat (first | rw [hre_neg] | rw [hre_re])
        rw [hio, hio]; simp)
    · have heval := massiveGrading_massiveDiracOp_diag_eval N lam m i₂
      have hoi : ∀ (s : Fin 2),
          (⟪(stdRealVec N (.inr (p₁, r₁))).1, (diagRealSpinor N i₂ s).1⟫_ℂ).re = 0 :=
        fun s ↦ by rw [← stdRealVec_inl, real_inner_stdRealVec]; simp
      rw [hσ_inr, hσ_inl]
      simp only [reduceCtorEq, ↓reduceDIte]
      rcases hfin2 r₂ with hr₂ | hr₂ <;> (
        rw [hr₂, stdRealVec_inl]
        first | rw [heval.1] | rw [heval.2]
        rw [inner_smul_right]; repeat (first | rw [hre_neg] | rw [hre_re])
        rw [hoi]; simp)
    · have heval := massiveGrading_massiveDiracOp_offDiag_eval N lam m p₂
      have hoff2 : ∀ (a b : ℝ) (s₁ s₂ : Fin 4),
          a * (⟪(stdRealVec N (.inr (p₁, r₁))).1, (offDiagRealSpinor N p₂ s₁).1⟫_ℂ).re +
            b * (⟪(stdRealVec N (.inr (p₁, r₁))).1, (offDiagRealSpinor N p₂ s₂).1⟫_ℂ).re =
          if p₁ = p₂ then (if r₁ = s₁ then a else 0) + (if r₁ = s₂ then b else 0)
          else 0 := fun a b s₁ s₂ ↦ by
        rw [← stdRealVec_inr, ← stdRealVec_inr, real_inner_stdRealVec, real_inner_stdRealVec]
        by_cases hp : p₁ = p₂ <;> simp [hp]
      rw [hσ_inr, hσ_inr]
      rcases hfin4 r₂ with hr₂ | hr₂ | hr₂ | hr₂ <;> (
        rw [hr₂]
        first
          | rw [stdRealVec_inr N p₂ 0, heval.1]
          | rw [stdRealVec_inr N p₂ 1, heval.2.1]
          | rw [stdRealVec_inr N p₂ 2, heval.2.2.1]
          | rw [stdRealVec_inr N p₂ 3, heval.2.2.2]
        rw [inner_add_right, Complex.add_re, inner_smul_right, inner_smul_right]
        repeat (first | rw [hre_neg] | rw [hre_re])
        rw [hoff2]
        by_cases hp : p₁ = p₂
        · subst hp; simp only [↓reduceDIte, cast_eq, blockDiagMatrix]
          rcases hfin4 r₁ with hr₁ | hr₁ | hr₁ | hr₁ <;> rw [hr₁] <;> simp [offDiagBlockMat4]
        · simp [hp])
  have hdet_eq :
      (reducedFermionicMatrix N (ProbabilityTheory.isHermitian_diagReal lam) m
          (stdRealFermionBasis N)).det =
        (Matrix.blockDiagonal' (blockDiagMatrix N lam m)).det := by
    rw [← Matrix.det_reindex_self e.symm, hmat]
  have h2 : ∀ (hd : DecidableEq (Fin 2)) (hf : Fintype (Fin 2)),
      @Matrix.det (Fin 2) hd hf ℝ _ (diagBlockMat2 m) = m ^ 2 := fun hd hf ↦ by
    cases Subsingleton.elim hf (Fin.fintype 2); cases Subsingleton.elim hd (instDecidableEqFin 2)
    exact det_diagBlockMat2 m
  have h4 : ∀ (hd : DecidableEq (Fin 4)) (hf : Fintype (Fin 4)) (δ : ℝ),
      @Matrix.det (Fin 4) hd hf ℝ _ (offDiagBlockMat4 m δ) = (m ^ 2 + δ ^ 2) ^ 2 :=
    fun hd hf δ ↦ by
      cases Subsingleton.elim hf (Fin.fintype 4); cases Subsingleton.elim hd (instDecidableEqFin 4)
      exact det_offDiagBlockMat4 m δ
  rw [hdet_eq, Matrix.det_blockDiagonal', Fintype.prod_sum_type]
  simp only [blockDiagMatrix, h2, h4, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]
  rw [Finset.prod_pow]; congr 1; congr 1
  exact (Finset.prod_subtype (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2))
    (fun p ↦ by simp) (fun p ↦ m ^ 2 + (lam p.1 - lam p.2) ^ 2)).symm

private theorem reducedFermionicMatrix_realPairEigenbasis_det {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (m : ℝ) :
    (reducedFermionicMatrix N hH m (realPairEigenbasis hH)).det =
      m ^ (2 * N) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (m ^ 2 + (hH.eigenvalues p.1 - hH.eigenvalues p.2) ^ 2)) ^ 2 := by
  have hmat : reducedFermionicMatrix N hH m (realPairEigenbasis hH) =
      reducedFermionicMatrix N (ProbabilityTheory.isHermitian_diagReal hH.eigenvalues) m
        (stdRealFermionBasis N) := by
    ext i j
    simp only [reducedFermionicMatrix_apply, realPairEigenbasis, Module.Basis.map_apply]
    exact reducedFermionicForm_matUnitaryConj hH m _ _
  rw [hmat, reducedFermionicMatrix_diagReal_det]

private theorem reducedFermionicMatrix_congr_basis {n : ℕ} (N : ℕ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (m : ℝ)
    (b₀ b : Module.Basis (Fin n) ℝ (realFermionSubspace N)) :
    reducedFermionicMatrix N hH m b =
      (b₀.toMatrix b)ᵀ * reducedFermionicMatrix N hH m b₀ * b₀.toMatrix b := by
  ext i j
  let P := b₀.toMatrix b
  have hbi : b i = ∑ k : Fin n, P k i • b₀ k := by
    conv_lhs => rw [← b₀.sum_repr (b i)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [P]; rw [Module.Basis.toMatrix_apply]
  have hbj : b j = ∑ l : Fin n, P l j • b₀ l := by
    conv_lhs => rw [← b₀.sum_repr (b j)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [P]; rw [Module.Basis.toMatrix_apply]
  rw [reducedFermionicMatrix_apply, hbi, hbj]
  have hsumL : ∀ (s : Finset (Fin n)) (f : Fin n → realFermionSubspace N)
      (ψ : realFermionSubspace N),
      reducedFermionicForm N hH m (∑ k ∈ s, f k) ψ =
        ∑ k ∈ s, reducedFermionicForm N hH m (f k) ψ := by
    intro s f ψ
    induction s using Finset.induction_on with
    | empty => simp [reducedFermionicForm_apply]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, reducedFermionicForm_add_left, ih, Finset.sum_insert ha]
  have hsumR : ∀ (s : Finset (Fin n)) (ψ : realFermionSubspace N)
      (g : Fin n → realFermionSubspace N),
      reducedFermionicForm N hH m ψ (∑ l ∈ s, g l) =
        ∑ l ∈ s, reducedFermionicForm N hH m ψ (g l) := by
    intro s ψ g
    induction s using Finset.induction_on with
    | empty => simp [reducedFermionicForm_apply]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, reducedFermionicForm_add_right, ih, Finset.sum_insert ha]
  rw [hsumL]
  simp_rw [reducedFermionicForm_smul_left, hsumR, reducedFermionicForm_smul_right]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, reducedFermionicMatrix_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp [P]; ring

private theorem toMatrix_det_sq_eq_one_of_orthonormal {n : ℕ} (N : ℕ)
    (b₀ b : Module.Basis (Fin n) ℝ (realFermionSubspace N))
    (hb₀ : ∀ i j : Fin n, (⟪(b₀ i).1, (b₀ j).1⟫_ℂ).re = if i = j then 1 else 0)
    (hb : ∀ i j : Fin n, (⟪(b i).1, (b j).1⟫_ℂ).re = if i = j then 1 else 0) :
    (b₀.toMatrix b).det ^ 2 = 1 := by
  let P : Fin n → Fin n → ℝ := b₀.toMatrix b
  have hcoord : ∀ idx : Fin n, (b idx).1 = ∑ k : Fin n, (P k idx : ℂ) • (b₀ k).1 := fun idx ↦ by
    have hsum : b idx = ∑ k : Fin n, P k idx • b₀ k := by
      conv_lhs => rw [← b₀.sum_repr (b idx)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [P]; rw [Module.Basis.toMatrix_apply]
    have hsum' := congrArg Subtype.val hsum
    rw [Submodule.coe_sum] at hsum'
    rw [hsum']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SetLike.val_smul, ← algebraMap_smul ℂ, Complex.coe_algebraMap]
  have horth : (b₀.toMatrix b)ᵀ * (b₀.toMatrix b) = 1 := by
    ext i j
    have hinner := hb i j
    rw [hcoord i, hcoord j, sum_inner, Complex.re_sum] at hinner
    simp_rw [inner_sum, Complex.re_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Complex.re_ofReal_mul, hb₀, ← Finset.mul_sum] at hinner
    have hcol : ∑ k : Fin n, P k i * ∑ l : Fin n, P l j * (if k = l then (1 : ℝ) else 0) =
        ∑ k : Fin n, P k i * P k j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp
    rw [hcol] at hinner
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, P] using hinner
  have hdet := congrArg Matrix.det horth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
  exact hdet

/-- General basis-change Jacobian formula for `reducedBerezinIntegral`: for any ordered
`ℝ`-basis `b` of `realFermionSubspace N`, `(reducedBerezinIntegral N hH m b)^2` scales by
`((stdRealFermionBasis N).toMatrix b).det ^ 2`. -/
theorem reducedBerezinIntegral_sq_eq_prod_eig_general {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ)
    (b : Module.Basis (Fin (2 * N ^ 2)) ℝ (realFermionSubspace N)) :
    (reducedBerezinIntegral N hH m b) ^ 2 =
      ((stdRealFermionBasis N).toMatrix b).det ^ 2 *
        (m ^ (2 * N) *
          (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            (m ^ 2 + (hH.eigenvalues p.1 - hH.eigenvalues p.2) ^ 2)) ^ 2) := by
  have hU_orth : ((stdRealFermionBasis N).toMatrix (realPairEigenbasis hH)).det ^ 2 = 1 :=
    toMatrix_det_sq_eq_one_of_orthonormal N (stdRealFermionBasis N) (realPairEigenbasis hH)
      (stdRealFermionBasis_orthonormal N) (realPairEigenbasis_orthonormal hH)
  have hP_comp : (realPairEigenbasis hH).toMatrix b =
      (realPairEigenbasis hH).toMatrix (stdRealFermionBasis N) *
        (stdRealFermionBasis N).toMatrix b :=
    (Module.Basis.toMatrix_mul_toMatrix (realPairEigenbasis hH) (stdRealFermionBasis N) b).symm
  have hinv_det :
      ((realPairEigenbasis hH).toMatrix (stdRealFermionBasis N)).det ^ 2 = 1 := by
    have hm := congrArg Matrix.det
      (Module.Basis.toMatrix_mul_toMatrix (stdRealFermionBasis N) (realPairEigenbasis hH)
        (stdRealFermionBasis N))
    rw [Module.Basis.toMatrix_self, Matrix.det_one, Matrix.det_mul] at hm
    have hsq := congrArg (· ^ 2) hm
    rw [mul_pow, one_pow, hU_orth, one_mul] at hsq
    exact hsq
  have hP_det : ((realPairEigenbasis hH).toMatrix b).det ^ 2 =
      ((stdRealFermionBasis N).toMatrix b).det ^ 2 := by
    rw [hP_comp, Matrix.det_mul, mul_pow, hinv_det, one_mul]
  rw [(reducedBerezinIntegral_eq_pfaffian N hH m b).2,
    reducedFermionicMatrix_congr_basis N hH m (realPairEigenbasis hH) b,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    reducedFermionicMatrix_realPairEigenbasis_det hH m,
    mul_right_comm, ← sq, hP_det]

/-- **Reduced fermionic action Berezin–Pfaffian identity (`eq:reduced_fermionic_action`)**:
for any `N`, Hermitian `H`, real `m`, and any orthonormal `ℝ`-basis `b` of `realFermionSubspace N`
(with respect to `Re ⟪·, ·⟫_ℂ`), `(reducedBerezinIntegral N hH m b) ^ 2 =
m ^ (2 * N) * (∏_{i < j} (m ^ 2 + (λ_i - λ_j) ^ 2)) ^ 2`. -/
theorem reducedBerezinIntegral_sq_eq_prod_eig {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ)
    (b : Module.Basis (Fin (2 * N ^ 2)) ℝ (realFermionSubspace N))
    (hb : ∀ i j : Fin (2 * N ^ 2), (⟪(b i).1, (b j).1⟫_ℂ).re = if i = j then 1 else 0) :
    (reducedBerezinIntegral N hH m b) ^ 2 =
      m ^ (2 * N) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (m ^ 2 + (hH.eigenvalues p.1 - hH.eigenvalues p.2) ^ 2)) ^ 2 := by
  have hP : ((stdRealFermionBasis N).toMatrix b).det ^ 2 = 1 :=
    toMatrix_det_sq_eq_one_of_orthonormal N (stdRealFermionBasis N) b
      (stdRealFermionBasis_orthonormal N) hb
  rw [reducedBerezinIntegral_sq_eq_prod_eig_general hH m b, hP, one_mul]

/-- Canonical `H`-independent evaluation of `reducedBerezinIntegral` on `stdRealFermionBasis N`.
-/
theorem reducedBerezinIntegral_sq_eq_prod_eig_std {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ) :
    (reducedBerezinIntegral N hH m (stdRealFermionBasis N)) ^ 2 =
      m ^ (2 * N) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (m ^ 2 + (hH.eigenvalues p.1 - hH.eigenvalues p.2) ^ 2)) ^ 2 :=
  reducedBerezinIntegral_sq_eq_prod_eig hH m (stdRealFermionBasis N)
    (stdRealFermionBasis_orthonormal N)

/-- Modulus form of `eq:reduced_fermionic_action` for any orthonormal `ℝ`-basis `b` of
`realFermionSubspace N`:
`|reducedBerezinIntegral N hH m b| = |m|^N * ∏_{i < j} (m^2 + (λ_i - λ_j)^2)`. -/
theorem reducedBerezinIntegral_abs_eq_prod_eig {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (m : ℝ)
    (b : Module.Basis (Fin (2 * N ^ 2)) ℝ (realFermionSubspace N))
    (hb : ∀ i j : Fin (2 * N ^ 2), (⟪(b i).1, (b j).1⟫_ℂ).re = if i = j then 1 else 0) :
    |reducedBerezinIntegral N hH m b| =
      |m| ^ N *
        ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (m ^ 2 + (hH.eigenvalues p.1 - hH.eigenvalues p.2) ^ 2) := by
  have hsq := reducedBerezinIntegral_sq_eq_prod_eig hH m b hb
  have hprod_nn : 0 ≤ ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      (m ^ 2 + (hH.eigenvalues p.1 - hH.eigenvalues p.2) ^ 2) :=
    Finset.prod_nonneg fun p _ ↦ add_nonneg (sq_nonneg m) (sq_nonneg _)
  have hsq' : (|reducedBerezinIntegral N hH m b|) ^ 2 =
      (|m| ^ N *
        ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (m ^ 2 + (hH.eigenvalues p.1 - hH.eigenvalues p.2) ^ 2)) ^ 2 := by
    rw [sq_abs, hsq, mul_pow]
    conv_rhs => rw [← pow_mul, mul_comm N 2, pow_mul, sq_abs, ← pow_mul]
  exact (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (pow_nonneg (abs_nonneg _) _) hprod_nn)).mp hsq'

/-- Unitary-invariant matrix density for the fermionic quartic `(0, 1)`-fuzzy Dirac ensemble
(`eq:fermionic_eigenvalue_model` at matrix level), combining `Tr(g_4 D^4 + g_2 D^2)`,
`a (Re Tr H)^2`, and the fermionic determinant factor `∏_{i, j} (m^2 + (λ_i - λ_j)^2)^{β₂ / 4}`
(`β_2 = 2` for complex Grassmann action and `β_2 = 1` for reduced real action). -/
def fermionicMatrixWeight (g4 g2 a β2 m : ℝ) {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  if hH : H.IsHermitian then
    Real.exp (-((LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
        ((g4 : ℂ) • (massiveDiracOp N H m).toLinearMap ^ 4 +
          (g2 : ℂ) • (massiveDiracOp N H m).toLinearMap ^ 2)).re +
      a * H.trace.re ^ 2)) *
    (∏ i : Fin N, ∏ j : Fin N,
      (m ^ 2 + (hH.eigenvalues i - hH.eigenvalues j) ^ 2) ^ (β2 / 4))
  else 0

/-- Eigenvalue expression of `fermionicMatrixWeight` on diagonal Hermitian matrices `diagReal lam`.
-/
theorem fermionicMatrixWeight_diagReal (g4 g2 a β2 m : ℝ) {N : ℕ} (lam : Fin N → ℝ)
    (hm : m ≠ 0) :
    fermionicMatrixWeight g4 g2 a β2 m (ProbabilityTheory.diagReal lam) =
      Real.exp (-(∑ i : Fin N, ∑ j : Fin N,
        (2 * g4 * (m ^ 2 + (lam i - lam j) ^ 2) ^ 2 +
          2 * g2 * (m ^ 2 + (lam i - lam j) ^ 2) -
          (β2 / 4) * Real.log (m ^ 2 + (lam i - lam j) ^ 2))) - a * (∑ i : Fin N, lam i) ^ 2) := by
  have hH := ProbabilityTheory.isHermitian_diagReal lam
  rw [fermionicMatrixWeight]
  split_ifs
  have htr : (ProbabilityTheory.diagReal lam).trace.re = ∑ i : Fin N, lam i := by
    rw [Matrix.trace, Complex.re_sum]
    simp [ProbabilityTheory.diagReal_apply]
  have ht4 : LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
      ((massiveDiracOp N (ProbabilityTheory.diagReal lam) m).toLinearMap ^ 4) =
      2 * ∑ i : Fin N, ∑ j : Fin N, (((m ^ 2 + (lam i - lam j) ^ 2) ^ 2 : ℝ) : ℂ) :=
    trace_massiveDiracOp_diagReal_even_pow N lam m 2
  have ht2 : LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
      ((massiveDiracOp N (ProbabilityTheory.diagReal lam) m).toLinearMap ^ 2) =
      2 * ∑ i : Fin N, ∑ j : Fin N, (((m ^ 2 + (lam i - lam j) ^ 2 : ℝ) : ℂ)) := by
    simpa using trace_massiveDiracOp_diagReal_even_pow N lam m 1
  have hre : (LinearMap.trace ℂ (Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin 2)))
      ((g4 : ℂ) • (massiveDiracOp N (ProbabilityTheory.diagReal lam) m).toLinearMap ^ 4 +
        (g2 : ℂ) • (massiveDiracOp N (ProbabilityTheory.diagReal lam) m).toLinearMap ^ 2)).re =
      ∑ i : Fin N, ∑ j : Fin N,
        (2 * g4 * (m ^ 2 + (lam i - lam j) ^ 2) ^ 2 + 2 * g2 * (m ^ 2 + (lam i - lam j) ^ 2)) := by
    rw [map_add, map_smul, map_smul, ht4, ht2]
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    ring
  have hmult :
      Multiset.map hH.eigenvalues Finset.univ.val = Multiset.map lam Finset.univ.val := by
    have hdiag : ProbabilityTheory.diagReal lam = Matrix.diagonal (fun k ↦ (lam k : ℂ)) := by
      ext r c; rw [ProbabilityTheory.diagReal_apply, Matrix.diagonal_apply]
    have hcp : (ProbabilityTheory.diagReal lam).charpoly =
        ∏ k : Fin N, (Polynomial.X - Polynomial.C (lam k : ℂ)) := by
      rw [hdiag, Matrix.charpoly_diagonal]
    have hroots := hH.roots_charpoly_eq_eigenvalues
    rw [hcp] at hroots
    have hprod_eq : (∏ k : Fin N, (Polynomial.X - Polynomial.C (lam k : ℂ))) =
        ((Finset.univ.val.map fun k ↦ (lam k : ℂ)).map
          fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]
      exact Finset.prod_eq_multiset_prod Finset.univ
        (fun k : Fin N ↦ Polynomial.X - Polynomial.C (lam k : ℂ))
    rw [hprod_eq, Polynomial.roots_multiset_prod_X_sub_C] at hroots
    have hmap_eq : Multiset.map Complex.ofReal (Finset.univ.val.map lam) =
        Multiset.map Complex.ofReal (Finset.univ.val.map hH.eigenvalues) := by
      rw [Multiset.map_map, Multiset.map_map]
      exact hroots
    exact ((Multiset.map_eq_map Complex.ofReal_injective).mp hmap_eq).symm
  have hprod_spec :
      (∏ i : Fin N, ∏ j : Fin N,
        (m ^ 2 + (hH.eigenvalues i - hH.eigenvalues j) ^ 2) ^ (β2 / 4)) =
      ∏ i : Fin N, ∏ j : Fin N, (m ^ 2 + (lam i - lam j) ^ 2) ^ (β2 / 4) := by
    have hmul_eq : ∀ (g : Fin N → ℝ) (f : ℝ → ℝ → ℝ),
        (∏ i : Fin N, ∏ j : Fin N, f (g i) (g j)) =
          ((Finset.univ.val.map g).map fun x ↦
            ((Finset.univ.val.map g).map (f x)).prod).prod := fun g f ↦ by
      simp only [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
    rw [hmul_eq hH.eigenvalues (fun x y ↦ (m ^ 2 + (x - y) ^ 2) ^ (β2 / 4)),
      hmul_eq lam (fun x y ↦ (m ^ 2 + (x - y) ^ 2) ^ (β2 / 4)), hmult]
  have hlog :
      (∏ i : Fin N, ∏ j : Fin N, (m ^ 2 + (lam i - lam j) ^ 2) ^ (β2 / 4)) =
        Real.exp (∑ i : Fin N, ∑ j : Fin N,
          (β2 / 4) * Real.log (m ^ 2 + (lam i - lam j) ^ 2)) := by
    have hpos : ∀ i j : Fin N, 0 < m ^ 2 + (lam i - lam j) ^ 2 := fun i j ↦ by
      linarith [sq_pos_of_ne_zero hm, sq_nonneg (lam i - lam j)]
    simp_rw [fun i j ↦ Real.rpow_def_of_pos (hpos i j) (β2 / 4), mul_comm (Real.log _)]
    simp only [← Real.exp_sum]
  rw [hre, htr, hprod_spec, hlog, ← Real.exp_add]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

/-- **Weyl integration reduction (`eq:fermionic_eigenvalue_model`)**: via
`ProbabilityTheory.integral_gueMat_unitaryInvariant_eq_vandermonde`, any measurable
unitary-invariant fermionic matrix expectation on `Fin N × Fin N → ℝ` (parameterizing
`H = gueMat g`) reduces to `hermitianWeylConst N` times the `N`-eigenvalue integral with
Vandermonde weight `∏_{i < j} (λ_i - λ_j)^2` (Dyson exponent `β = 2`), which matches
`eigenvalueWeight 2 2 (fermionicInteraction g4 g2 β2 m a)` up to the normalization factor
`hermitianWeylConst N`. -/
theorem integral_fermionicMatrixWeight_eq_vandermonde (N : ℕ) (hN : 1 ≤ N)
    {Φ : Matrix (Fin N) (Fin N) ℂ → ℝ} (hΦ_meas : Measurable Φ)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin N) ℂ) (H : Matrix (Fin N) (Fin N) ℂ),
      H.IsHermitian →
      Φ ((U : Matrix (Fin N) (Fin N) ℂ) * H * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) = Φ H)
    (hΦ_int : Integrable (fun lam : Fin N → ℝ ↦
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (lam p.1 - lam p.2) ^ 2) * Φ (ProbabilityTheory.diagReal lam)) volume) :
    ∫ g : Fin N × Fin N → ℝ, Φ (ProbabilityTheory.gueMat g) ∂volume =
      ProbabilityTheory.hermitianWeylConst N *
        ∫ lam : Fin N → ℝ,
          (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            (lam p.1 - lam p.2) ^ 2) * Φ (ProbabilityTheory.diagReal lam) ∂volume :=
  ProbabilityTheory.integral_gueMat_unitaryInvariant_eq_vandermonde N hN hΦ_meas hinv hΦ_int

/-- Exact Vandermonde–eigenvalue identification for `fermionicInteraction` at `β = 2`:
`∏_{i < j} (λ_i - λ_j)^2 * exp(-N^2 Sym_N (fermionicInteraction g4 g2 β2 m a) λ) =
eigenvalueWeight 2 2 (fermionicInteraction g4 g2 β2 m a) N λ`. -/
theorem vandermonde_sq_mul_exp_eq_eigenvalueWeight (g4 g2 β2 m a : ℝ) {N : ℕ}
    (lam : Fin N → ℝ) :
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        (lam p.1 - lam p.2) ^ 2) *
      Real.exp (-(N : ℝ) ^ 2 * symmAvg 2 N (fermionicInteraction g4 g2 β2 m a) lam) =
      eigenvalueWeight 2 2 (fermionicInteraction g4 g2 β2 m a) N lam := by
  rw [eigenvalueWeight_apply, mul_comm]
  congr 1
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hpow : ∀ p : Fin N × Fin N, |lam p.1 - lam p.2| ^ ((2 : ℝ) / 2) = |lam p.1 - lam p.2| :=
    fun p ↦ by rw [h2, Real.rpow_one]
  rw [Finset.prod_congr rfl fun p _ ↦ hpow p]
  have hdisj : Disjoint
      (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2))
      (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have hunion :
      Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2) ∪
        Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1) =
      Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hgt :
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), |lam p.1 - lam p.2|) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), |lam p.1 - lam p.2| := by
    refine Finset.prod_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun a _ b _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, by ext <;> rfl⟩)
      (fun p _ ↦ abs_sub_comm _ _)
  rw [← hunion, Finset.prod_union hdisj, hgt, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [← sq, sq_abs]

/-- **Massless `m = 0` Dyson shift (`β ↦ β + β_2`)**: off the diagonal (`∀ i ≠ j, λ_i ≠ λ_j`),
combining the fermionic `m = 0` weight `∏_{i ≠ j} |λ_i - λ_j|^{β_2 / 2}` with the Vandermonde
factor `∏_{i ≠ j} |λ_i - λ_j|^{β / 2}` shifts the Dyson exponent from `β` to `β + β_2` (`3` for
the reduced `m = 0` Hermitian model `β = 2, β_2 = 1`, and `4` for the unreduced `m = 0` model). -/
theorem fermionicWeight_massless_eq_dyson_shift (β β2 : ℝ) {N : ℕ} {lam : Fin N → ℝ}
    (hdiff : ∀ i j : Fin N, i ≠ j → lam i ≠ lam j) :
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
        |lam p.1 - lam p.2| ^ (β / 2)) *
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
        |lam p.1 - lam p.2| ^ (β2 / 2)) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
        |lam p.1 - lam p.2| ^ ((β + β2) / 2) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpos : 0 < |lam p.1 - lam p.2| :=
    abs_pos.mpr (sub_ne_zero.mpr (hdiff p.1 p.2 (Finset.mem_filter.mp hp).2))
  rw [← Real.rpow_add hpos, add_div]

end ReducedFermionicPfaffian

end Papers.arxiv_2405_05056
end
