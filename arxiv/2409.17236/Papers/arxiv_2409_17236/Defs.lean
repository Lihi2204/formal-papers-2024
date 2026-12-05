module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Azodi, Benjamin Lienhard, Herschel
   A. Rabitz, "Measuring Entanglement by Exploiting its Anti-symmetric Nature", arXiv:2409.17236
   (v1), https://arxiv.org/abs/2409.17236v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-!
# Core Definitions for Anti-Symmetric Geometric Entanglement Measures

This module establishes the bipartite Hilbert-space carriers, projected states, reduced density
matrix, Rényi entropies, entanglement measure `Q̃_M^(2)`, exterior wedge covectors, Gram inner
product, and higher-order squared volumes `|v_r|^2` for `arXiv:2409.17236v1`, built on top of
canonical `Matrix.pureVecDensity`, `Matrix.purity`, `Matrix.linearEntropy`, and
`Matrix.vonNeumannEntropy` carriers from `PaperLib.InformationTheory.QuantumEntropy.Bipartite`.

## Main declarations

- `bipartiteCoeff`, `projectedR`, `projectedM`: bipartite coefficient array and partial
  inner-product projections `|j ψ⟩` and `|i ψ⟩` from Eqs. (1)–(2).
- `reducedDensityMatrix`, `reducedDensityOp`: reduced density matrix/operator
  `ρ_M = Tr_R(|ψ⟩⟨ψ|)` built from `Matrix.pureVecDensity`.
- `renyiTwoEntropy`, `renyiOrderEntropy`, `entanglementMeasureQ2`: Rényi entropies `H^(2)` and
  `H^(α)` and `Q̃_M^(2) = (1 / 2) S_L(ρ_M)` (using `Matrix.linearEntropy`).
- `braDual`, `braWedge`, `ketTensor`, `evalBraWedge`, `gramInner`, `gramNormSq`,
  `projectedWedgePairing`, `higherOrderVolumeSq`: exterior `r`-form covectors, Gram determinant
  pairing, and higher-order volumes `|v_r|^2`.

## Source correspondence

- `MainV3.tex` (`arXiv:2409.17236v1`, lines 269–347):
  - Eq.: `bipartiteCoeff`, `eq_sum_bipartiteCoeff`.
  - Eq.: `projectedR`, `projectedM`, `projectedR_basis_eq_sum`,
    `projectedM_basis_eq_sum`.
  - Reduced density matrix (line 295): `reducedDensityMatrix`, `reducedDensityOp`.
  - Eqs.,: `renyiTwoEntropy`, `entanglementMeasureQ2`
    (paired with canonical `Matrix.linearEntropy`).
  - Eqs.,,,:
    `braDual`, `braWedge`, `ketTensor`, `evalBraWedge`, `gramInner`, `gramNormSq`,
    `projectedWedgePairing`, `higherOrderVolumeSq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17236

open scoped InnerProductSpace ComplexOrder TensorProduct Matrix

section BipartiteState

variable {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
variable {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx]

/-- Coordinate coefficients `ψ_{j,i} = ⟨j ⊗ i | ψ⟩` of a bipartite pure state `ψ : HM ⊗[ℂ] HR`
relative to orthonormal bases `bM` of `HM` and `bR` of `HR`. -/
noncomputable def bipartiteCoeff (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) (j : MIdx) (i : RIdx) : ℂ :=
  ⟪bM j ⊗ₜ[ℂ] bR i, ψ⟫_ℂ

/-- Definitional unfolding of `bipartiteCoeff`. -/
theorem bipartiteCoeff_def (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) (j : MIdx) (i : RIdx) :
    bipartiteCoeff bM bR ψ j i = ⟪bM j ⊗ₜ[ℂ] bR i, ψ⟫_ℂ := by rfl

@[simp]
theorem bipartiteCoeff_eq_repr (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) (j : MIdx) (i : RIdx) :
    bipartiteCoeff bM bR ψ j i = (bM.tensorProduct bR).repr ψ (j, i) := by
  rw [bipartiteCoeff_def, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.tensorProduct_apply]

/-- Evaluation of `bipartiteCoeff` on a simple tensor `x ⊗ₜ y`. -/
theorem bipartiteCoeff_tmul (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (x : HM) (y : HR) (j : MIdx) (i : RIdx) :
    bipartiteCoeff bM bR (x ⊗ₜ[ℂ] y) j i = ⟪bM j, x⟫_ℂ * ⟪bR i, y⟫_ℂ := by
  simp only [bipartiteCoeff_def, TensorProduct.inner_tmul]

/-- Basis expansion `|ψ⟩ = ∑_{j, i} ψ_{j, i} |j⟩ ⊗ |i⟩` of a bipartite pure state. -/
theorem eq_sum_bipartiteCoeff (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    ψ = ∑ j : MIdx, ∑ i : RIdx, bipartiteCoeff bM bR ψ j i • (bM j ⊗ₜ[ℂ] bR i) := by
  have hsum := (bM.tensorProduct bR).sum_repr ψ
  calc
    ψ = ∑ p : MIdx × RIdx, (bM.tensorProduct bR).repr ψ p • (bM.tensorProduct bR) p := hsum.symm
    _ = ∑ j : MIdx, ∑ i : RIdx,
        (bM.tensorProduct bR).repr ψ (j, i) • (bM.tensorProduct bR) (j, i) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ j : MIdx, ∑ i : RIdx, bipartiteCoeff bM bR ψ j i • (bM j ⊗ₜ[ℂ] bR i) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [bipartiteCoeff_eq_repr, OrthonormalBasis.tensorProduct_apply]

/-- Parseval identity for the squared norm of a bipartite pure state in a product basis. -/
theorem norm_sq_eq_sum_bipartiteCoeff (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    ‖ψ‖ ^ 2 = ∑ j : MIdx, ∑ i : RIdx, ‖bipartiteCoeff bM bR ψ j i‖ ^ 2 := by
  have hnorm : ‖(bM.tensorProduct bR).repr ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
  rw [← hnorm, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bipartiteCoeff_eq_repr]

/-- Normalization condition `‖ψ‖ = 1` expressed in terms of expansion coefficients. -/
theorem isNormalizedState_iff_sum_norm_sq (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    QuantumInformation.IsNormalizedState ψ ↔
      ∑ j : MIdx, ∑ i : RIdx, ‖bipartiteCoeff bM bR ψ j i‖ ^ 2 = 1 := by
  rw [QuantumInformation.isNormalizedState_iff, ← norm_sq_eq_sum_bipartiteCoeff bM bR ψ]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg ψ]

/-- Projected state `|u ψ⟩ := (⟨u| ⊗ I_R) |ψ⟩` in subsystem `HR`. -/
noncomputable def projectedR (u : HM) : HM ⊗[ℂ] HR →ₗ[ℂ] HR :=
  TensorProduct.lid ℂ HR ∘ₗ ((InnerProductSpace.toDualMap ℂ HM u).toLinearMap.rTensor HR)

/-- Definitional unfolding of `projectedR`. -/
theorem projectedR_def (u : HM) :
    projectedR (HR := HR) u =
      TensorProduct.lid ℂ HR ∘ₗ ((InnerProductSpace.toDualMap ℂ HM u).toLinearMap.rTensor HR) := by
  rfl

@[simp]
theorem projectedR_tmul (u x : HM) (y : HR) :
    projectedR u (x ⊗ₜ[ℂ] y) = ⟪u, x⟫_ℂ • y := by
  simp [projectedR_def, InnerProductSpace.toDualMap_apply_apply]

/-- Expansion `|j ψ⟩ = ∑ i, ψ_{j,i} |i⟩` of the projected vector in `HR`. -/
theorem projectedR_basis_eq_sum (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) (j : MIdx) :
    projectedR (bM j) ψ = ∑ i : RIdx, bipartiteCoeff bM bR ψ j i • bR i := by
  classical
  conv_lhs => rw [eq_sum_bipartiteCoeff bM bR ψ]
  simp only [map_sum, map_smul, projectedR_tmul]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [orthonormal_iff_ite.mp bM.orthonormal j j]; simp only [↓reduceIte, one_smul]
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [bM.orthonormal.2 (Ne.symm hj'), zero_smul, smul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

@[simp]
theorem inner_projectedR (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) (j : MIdx) (i : RIdx) :
    ⟪bR i, projectedR (bM j) ψ⟫_ℂ = bipartiteCoeff bM bR ψ j i := by
  classical
  rw [projectedR_basis_eq_sum bM bR ψ j, inner_sum, Finset.sum_eq_single i]
  · simp [inner_smul_right]
  · intro i' _ hi'
    rw [inner_smul_right, bR.orthonormal.2 (Ne.symm hi'), mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Projected state `|v ψ⟩ := (I_M ⊗ ⟨v|) |ψ⟩` in subsystem `HM`. -/
noncomputable def projectedM (v : HR) : HM ⊗[ℂ] HR →ₗ[ℂ] HM :=
  TensorProduct.rid ℂ HM ∘ₗ ((InnerProductSpace.toDualMap ℂ HR v).toLinearMap.lTensor HM)

/-- Definitional unfolding of `projectedM`. -/
theorem projectedM_def (v : HR) :
    projectedM (HM := HM) v =
      TensorProduct.rid ℂ HM ∘ₗ ((InnerProductSpace.toDualMap ℂ HR v).toLinearMap.lTensor HM) := by
  rfl

@[simp]
theorem projectedM_tmul (v : HR) (x : HM) (y : HR) :
    projectedM v (x ⊗ₜ[ℂ] y) = ⟪v, y⟫_ℂ • x := by
  simp [projectedM_def, InnerProductSpace.toDualMap_apply_apply]

/-- Expansion `|i ψ⟩ = ∑ j, ψ_{j,i} |j⟩` of the projected vector in `HM`. -/
theorem projectedM_basis_eq_sum (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) (i : RIdx) :
    projectedM (bR i) ψ = ∑ j : MIdx, bipartiteCoeff bM bR ψ j i • bM j := by
  classical
  conv_lhs => rw [eq_sum_bipartiteCoeff bM bR ψ]
  simp only [map_sum, map_smul, projectedM_tmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [orthonormal_iff_ite.mp bR.orthonormal i i]; simp only [↓reduceIte, one_smul]
  · intro i' _ hi'
    rw [bR.orthonormal.2 (Ne.symm hi'), zero_smul, smul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

@[simp]
theorem inner_projectedM (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) (j : MIdx) (i : RIdx) :
    ⟪bM j, projectedM (bR i) ψ⟫_ℂ = bipartiteCoeff bM bR ψ j i := by
  classical
  rw [projectedM_basis_eq_sum bM bR ψ i, inner_sum, Finset.sum_eq_single j]
  · simp [inner_smul_right]
  · intro j' _ hj'
    rw [inner_smul_right, bM.orthonormal.inner_eq_zero (Ne.symm hj'), mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Inner product `⟨j₁ ψ | j₂ ψ⟩ = ∑ i, star (ψ_{j₁,i}) * ψ_{j₂,i}`. -/
theorem inner_projectedR_projectedR (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) (j₁ j₂ : MIdx) :
    ⟪projectedR (bM j₁) ψ, projectedR (bM j₂) ψ⟫_ℂ =
      ∑ i : RIdx, star (bipartiteCoeff bM bR ψ j₁ i) * bipartiteCoeff bM bR ψ j₂ i := by
  classical
  rw [projectedR_basis_eq_sum bM bR ψ j₁, projectedR_basis_eq_sum bM bR ψ j₂, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · simp only [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp bR.orthonormal i i,
      ↓reduceIte, mul_one, ← Complex.star_def]
    ring
  · intro i' _ hi'
    rw [inner_smul_left, inner_smul_right, bR.orthonormal.2 hi'.symm, mul_zero, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end BipartiteState

section ReducedDensity

variable {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
variable {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx]

/-- Reduced density matrix `ρ_M = Tr_R(|ψ⟩⟨ψ|)` in the orthonormal basis `bM` of `HM`,
constructed from the canonical bipartite pure-state density `Matrix.pureVecDensity`. -/
noncomputable def reducedDensityMatrix (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) : Matrix MIdx MIdx ℂ :=
  Matrix.partialTraceRight
    (Matrix.pureVecDensity fun p : MIdx × RIdx ↦ bipartiteCoeff bM bR ψ p.1 p.2)

/-- Definitional unfolding of `reducedDensityMatrix`. -/
theorem reducedDensityMatrix_def (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    reducedDensityMatrix bM bR ψ =
      Matrix.partialTraceRight
        (Matrix.pureVecDensity fun p : MIdx × RIdx ↦ bipartiteCoeff bM bR ψ p.1 p.2) := by
  rfl

@[simp]
theorem reducedDensityMatrix_apply (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) (j₁ j₂ : MIdx) :
    reducedDensityMatrix bM bR ψ j₁ j₂ =
      ∑ i : RIdx, bipartiteCoeff bM bR ψ j₁ i * star (bipartiteCoeff bM bR ψ j₂ i) := by
  simp [reducedDensityMatrix_def, Matrix.partialTraceRight_apply]

/-- Reduced density operator `ρ_M = ∑ i, |i ψ⟩⟨i ψ|` acting on `HM`. -/
noncomputable def reducedDensityOp (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) : HM →L[ℂ] HM :=
  ∑ i : RIdx, InnerProductSpace.rankOne ℂ (projectedM (bR i) ψ) (projectedM (bR i) ψ)

/-- Definitional unfolding of `reducedDensityOp`. -/
theorem reducedDensityOp_def (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    reducedDensityOp bR ψ =
      ∑ i : RIdx, InnerProductSpace.rankOne ℂ (projectedM (bR i) ψ) (projectedM (bR i) ψ) := by
  rfl

/-- Matrix elements of `reducedDensityOp` in `bM` coincide with `reducedDensityMatrix`. -/
theorem inner_reducedDensityOp_eq_reducedDensityMatrix (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) (j₁ j₂ : MIdx) :
    ⟪bM j₁, reducedDensityOp bR ψ (bM j₂)⟫_ℂ = reducedDensityMatrix bM bR ψ j₁ j₂ := by
  simp only [reducedDensityOp_def, sum_apply,
    InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right,
    inner_projectedM, reducedDensityMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_conj_symm (projectedM (bR i) ψ) (bM j₂), inner_projectedM,
    ← Complex.star_def, mul_comm]

/-- Matrix entries of `ρ_M` satisfy `⟨j₁ | ρ_M | j₂⟩ = ⟨j₂ ψ | j₁ ψ⟩`. -/
theorem reducedDensityMatrix_apply_eq_inner_projectedR (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) (j₁ j₂ : MIdx) :
    reducedDensityMatrix bM bR ψ j₁ j₂ = ⟪projectedR (bM j₂) ψ, projectedR (bM j₁) ψ⟫_ℂ := by
  rw [reducedDensityMatrix_apply, inner_projectedR_projectedR bM bR ψ j₂ j₁]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The transpose `ρ_Mᵀ` equals the Gram matrix of the projected vectors `|j ψ⟩`. -/
theorem reducedDensityMatrix_transpose_eq_gram (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    (reducedDensityMatrix bM bR ψ)ᵀ = Matrix.gram ℂ (fun j ↦ projectedR (bM j) ψ) := by
  ext j₁ j₂
  simp only [Matrix.transpose_apply, Matrix.gram_apply,
    reducedDensityMatrix_apply_eq_inner_projectedR]

/-- `reducedDensityMatrix` is positive semidefinite. -/
theorem posSemidef_reducedDensityMatrix (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    (reducedDensityMatrix bM bR ψ).PosSemidef := by
  rw [reducedDensityMatrix_def]
  exact (Matrix.pureVecDensity_posSemidef _).partialTraceRight

/-- `reducedDensityMatrix` is Hermitian. -/
theorem isHermitian_reducedDensityMatrix (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    (reducedDensityMatrix bM bR ψ).IsHermitian :=
  (posSemidef_reducedDensityMatrix bM bR ψ).isHermitian

/-- Trace of `reducedDensityMatrix` equals `‖ψ‖^2` (as a complex scalar). -/
theorem trace_reducedDensityMatrix (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    (reducedDensityMatrix bM bR ψ).trace = (‖ψ‖ ^ 2 : ℂ) := by
  rw [reducedDensityMatrix_def, Matrix.trace_partialTraceRight, Matrix.trace_pureVecDensity,
    Fintype.sum_prod_type, ← norm_sq_eq_sum_bipartiteCoeff bM bR ψ]
  push_cast
  rfl

/-- When `ψ` is normalized (`IsNormalizedState ψ`), `reducedDensityMatrix bM bR ψ` is a
canonical density matrix (`Matrix.IsDensityMatrix`). -/
theorem isDensityMatrix_reducedDensityMatrix (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) {ψ : HM ⊗[ℂ] HR}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    (reducedDensityMatrix bM bR ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_reducedDensityMatrix bM bR ψ, ?_⟩
  rw [trace_reducedDensityMatrix, (QuantumInformation.isNormalizedState_iff ψ).mp hψ]
  simp

end ReducedDensity

section EntropiesAndVolumes

variable {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
variable {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx]

/-- Second-order Rényi entropy `H^(2)(ρ) = -ln Tr(ρ²) = -ln (ρ.purity)`. -/
noncomputable def renyiTwoEntropy (ρ : Matrix MIdx MIdx ℂ) : ℝ :=
  -Real.log ρ.purity

/-- Definitional unfolding of `renyiTwoEntropy`. -/
theorem renyiTwoEntropy_def (ρ : Matrix MIdx MIdx ℂ) :
    renyiTwoEntropy ρ = -Real.log ρ.purity := by rfl

/-- General order-`α` Rényi entropy `H^(α)(ρ) = (1 - α)⁻¹ ln Tr(ρ^α)`. -/
noncomputable def renyiOrderEntropy [DecidableEq MIdx] (α : ℝ)
    (ρ : Matrix MIdx MIdx ℂ) : ℝ :=
  (1 - α)⁻¹ * Real.log (RCLike.re (cfc (fun t : ℝ ↦ t ^ α) ρ).trace)

/-- Definitional unfolding of `renyiOrderEntropy`. -/
theorem renyiOrderEntropy_def [DecidableEq MIdx] (α : ℝ) (ρ : Matrix MIdx MIdx ℂ) :
    renyiOrderEntropy α ρ =
      (1 - α)⁻¹ * Real.log (RCLike.re (cfc (fun t : ℝ ↦ t ^ α) ρ).trace) := by
  rfl

/-- Second-order entanglement measure `Q̃_M^(2) = (1 / 2) S_L(ρ_M)`. -/
noncomputable def entanglementMeasureQ2
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) : ℝ :=
  (1 / 2 : ℝ) * (reducedDensityMatrix bM bR ψ).linearEntropy

/-- Definitional unfolding of `entanglementMeasureQ2`. -/
theorem entanglementMeasureQ2_def
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) :
    entanglementMeasureQ2 bM bR ψ =
      (1 / 2 : ℝ) * (reducedDensityMatrix bM bR ψ).linearEntropy := by
  rfl

/-- Riesz covariant vector (bra) `⟨v| : HR →ₗ[ℂ] ℂ` associated to `v : HR`. -/
noncomputable def braDual (v : HR) : Module.Dual ℂ HR :=
  (InnerProductSpace.toDualMap ℂ HR v).toLinearMap

/-- Definitional unfolding of `braDual`. -/
theorem braDual_def (v : HR) :
    braDual v = (InnerProductSpace.toDualMap ℂ HR v).toLinearMap := by rfl

@[simp]
theorem braDual_apply (v w : HR) : braDual v w = ⟪v, w⟫_ℂ := by
  simp [braDual_def, InnerProductSpace.toDualMap_apply_apply]

/-- Anti-symmetric exterior tensor product `⟨v₁| ∧ ... ∧ ⟨v_r|` realized in `⨂[ℂ]^r (Dual ℂ HR)`. -/
noncomputable def braWedge (r : ℕ) (v : Fin r → HR) : ⨂[ℂ]^r (Module.Dual ℂ HR) :=
  exteriorPower.toTensorPower ℂ (Module.Dual ℂ HR) r
    (exteriorPower.ιMulti ℂ r (fun k ↦ braDual (v k)))

/-- Definitional unfolding of `braWedge`. -/
theorem braWedge_def (r : ℕ) (v : Fin r → HR) :
    braWedge r v =
      exteriorPower.toTensorPower ℂ (Module.Dual ℂ HR) r
        (exteriorPower.ιMulti ℂ r (fun k ↦ braDual (v k))) := by rfl

/-- Pure tensor ket `|w₁⟩ ⊗ ... ⊗ |w_r⟩` in `⨂[ℂ]^r HR`. -/
noncomputable def ketTensor (r : ℕ) (w : Fin r → HR) : ⨂[ℂ]^r HR :=
  PiTensorProduct.tprod ℂ w

/-- Definitional unfolding of `ketTensor`. -/
theorem ketTensor_def (r : ℕ) (w : Fin r → HR) :
    ketTensor r w = PiTensorProduct.tprod ℂ w := by rfl

/-- Evaluation of an `r`-form covector in `⨂[ℂ]^r (Dual ℂ HR)` on a ket tensor in `⨂[ℂ]^r HR`. -/
noncomputable def evalBraWedge (r : ℕ) (ν : ⨂[ℂ]^r (Module.Dual ℂ HR)) (w : ⨂[ℂ]^r HR) : ℂ :=
  TensorPower.pairingDual ℂ HR r ν w

/-- Definitional unfolding of `evalBraWedge`. -/
theorem evalBraWedge_def (r : ℕ) (ν : ⨂[ℂ]^r (Module.Dual ℂ HR)) (w : ⨂[ℂ]^r HR) :
    evalBraWedge r ν w = TensorPower.pairingDual ℂ HR r ν w := by rfl

/-- Gram determinant inner product `⟨ν | μ⟩_G = det (⟨ν_i | μ_j⟩)` of two `r`-forms. -/
noncomputable def gramInner (r : ℕ) (ν μ : Fin r → HR) : ℂ :=
  Matrix.det (Matrix.of fun i j : Fin r ↦ ⟪ν i, μ j⟫_ℂ)

/-- Definitional unfolding of `gramInner`. -/
theorem gramInner_def (r : ℕ) (ν μ : Fin r → HR) :
    gramInner r ν μ = Matrix.det (Matrix.of fun i j : Fin r ↦ ⟪ν i, μ j⟫_ℂ) := by rfl

/-- On equal tuples `ν`, `gramInner r ν ν` equals the determinant of the canonical Mathlib
Gram matrix `Matrix.gram ℂ ν`. -/
theorem gramInner_self_eq_det_gram (r : ℕ) (ν : Fin r → HR) :
    gramInner r ν ν = (Matrix.gram ℂ ν).det := by
  rw [gramInner_def]
  rfl

/-- Squared Gram norm `|ν|² = Re ⟨ν | ν⟩_G` of a decomposable `r`-form. -/
noncomputable def gramNormSq (r : ℕ) (ν : Fin r → HR) : ℝ :=
  (gramInner r ν ν).re

/-- Definitional unfolding of `gramNormSq`. -/
theorem gramNormSq_def (r : ℕ) (ν : Fin r → HR) :
    gramNormSq r ν = (gramInner r ν ν).re := by rfl

/-- The squared Gram norm `gramNormSq r ν` is nonnegative. -/
theorem gramNormSq_nonneg (r : ℕ) (ν : Fin r → HR) : 0 ≤ gramNormSq r ν := by
  rw [gramNormSq_def, gramInner_self_eq_det_gram]
  exact (RCLike.nonneg_iff.mp (Matrix.posSemidef_gram ℂ ν).det_nonneg).1

/-- Individual `r`-th-order exterior pairing `(⟨j₁ψ| ∧ ... ∧ ⟨j_r ψ|)(|j₁ψ⟩ ⊗ ... ⊗ |j_r ψ⟩)`
for a tuple `a : Fin r → MIdx`. -/
noncomputable def projectedWedgePairing (bM : OrthonormalBasis MIdx ℂ HM)
    (ψ : HM ⊗[ℂ] HR) {r : ℕ} (a : Fin r → MIdx) : ℂ :=
  evalBraWedge r (braWedge r (fun k ↦ projectedR (bM (a k)) ψ))
    (ketTensor r (fun k ↦ projectedR (bM (a k)) ψ))

/-- Definitional unfolding of `projectedWedgePairing`. -/
theorem projectedWedgePairing_def (bM : OrthonormalBasis MIdx ℂ HM)
    (ψ : HM ⊗[ℂ] HR) {r : ℕ} (a : Fin r → MIdx) :
    projectedWedgePairing bM ψ a =
      evalBraWedge r (braWedge r (fun k ↦ projectedR (bM (a k)) ψ))
        (ketTensor r (fun k ↦ projectedR (bM (a k)) ψ)) := by rfl

/-- Total collective squared `r`-th-order volume `|v_r|²` summed over all strictly increasing
`r`-tuples `j₁ < ... < j_r` in `MIdx`. -/
noncomputable def higherOrderVolumeSq [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) (r : ℕ) : ℝ :=
  ∑ a : Fin r ↪o MIdx, (projectedWedgePairing bM ψ a).re

/-- Definitional unfolding of `higherOrderVolumeSq`. -/
theorem higherOrderVolumeSq_def [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) (r : ℕ) :
    higherOrderVolumeSq bM ψ r = ∑ a : Fin r ↪o MIdx, (projectedWedgePairing bM ψ a).re := by rfl

end EntropiesAndVolumes

end Papers.arxiv_2409_17236
