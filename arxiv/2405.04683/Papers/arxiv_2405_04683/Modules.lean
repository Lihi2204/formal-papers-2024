module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Multicomplex Ideals, Modules and Hilbert Spaces", arXiv:2405.04683v4,
   https://arxiv.org/abs/2405.04683v2, DOI: https://doi.org/10.1007/s00006-025-01373-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Conjugation
public import PaperLib.Algebra.Multicomplex.Defs
public import PaperLib.Algebra.Multicomplex.Idempotent
public import PaperLib.Algebra.Multicomplex.Perplex
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Free Multicomplex Modules, Matrices, and Linear Operators (`arXiv:2405.04683` §4.1–§4.3)

This module formalizes Section 4 (`\S 4.1`–`\S 4.3`) of Derek Courchesne and Sébastien Tremblay,
*Multicomplex Ideals, Modules and Hilbert Spaces* (`main.tex`,
`arXiv:2405.04683`), over the real multicomplex algebra `Multicomplex ℝ (n + 1)`:

- **§4.1 Bases and subspaces**: invariance of basis cardinality
  (`Papers.arxiv_2405_04683.card_basis_eq`), the reference complex subspace `V`
  (`Papers.arxiv_2405_04683.complexSubspace`, `Papers.arxiv_2405_04683.complexSubspaceBasis`,
  `Papers.arxiv_2405_04683.finrank_complexSubspace`), ket projectors `P_j : W → V`
  (`Papers.arxiv_2405_04683.projKet`) and canonical idempotent reconstruction, the null cone
  (`Papers.arxiv_2405_04683.InNullCone`) and exclusion of basis elements
  (`Papers.arxiv_2405_04683.not_inNullCone_of_mem_basis`), the idempotent subspaces `ε_k V`
  (`Papers.arxiv_2405_04683.idemComplexSubspace`,
  `Papers.arxiv_2405_04683.idemComplexSubspaceEquiv`), the internal direct-sum decomposition
  `W = ⨁ k, ε_k V` (`Papers.arxiv_2405_04683.directSum_idemComplexSubspace`,
  `Papers.arxiv_2405_04683.finrank_complex_module`), projected bases
  (`Papers.arxiv_2405_04683.projKetBasis`), and basis independence of vanishing projections
  (`Papers.arxiv_2405_04683.projKet_eq_zero_iff_other_basis`).
- **§4.2 Multicomplex matrices and determinants**: complex component matrices `A_{\hat{k}}`
  (`Papers.arxiv_2405_04683.projMatrix`), canonical idempotent matrix decomposition
  (`Papers.arxiv_2405_04683.matrix_eq_sum_canonIdem_smul_projMatrix`), determinant splitting
  (`Papers.arxiv_2405_04683.det_matrix_eq_sum_canonIdem`,
  `Papers.arxiv_2405_04683.projℂ_det_matrix`), singularity
  (`Papers.arxiv_2405_04683.IsSingularMatrix`,
  `Papers.arxiv_2405_04683.isSingularMatrix_iff_isZeroDivisor_det`), and matrix invertibility and
  explicit inverse formula (`Papers.arxiv_2405_04683.isUnit_matrix_iff_not_isSingularMatrix`,
  `Papers.arxiv_2405_04683.matrix_inv_eq_sum_canonIdem`).
- **§4.3 Linear operators**: projected operators `A_{\hat{j}}`
  (`Papers.arxiv_2405_04683.projOp`, `Papers.arxiv_2405_04683.projOpV`), commutation with `P_j`
  and invariance of `V`, null-cone operators (`Papers.arxiv_2405_04683.IsNullConeOp`),
  multicomplex eigenpairs (`Papers.arxiv_2405_04683.IsMulticomplexEigenpair`,
  `Papers.arxiv_2405_04683.projOpV_apply_of_isMulticomplexEigenpair`), the `ℂ`-algebra isomorphism
  onto `Fin (2 ^ n) → End_ℂ(V)` (`Papers.arxiv_2405_04683.projOpVAlgEquiv`), matrix
  representation (`Papers.arxiv_2405_04683.op_toMatrix_equiv`,
  `Papers.arxiv_2405_04683.projMatrix_toMatrix`), and a concrete bicomplex rank-2 witness
  (`Papers.arxiv_2405_04683.bicomplex_module_witness`).

## Main declarations

- `Papers.arxiv_2405_04683.card_basis_eq`, `Papers.arxiv_2405_04683.complexSubspace`,
  `Papers.arxiv_2405_04683.complexSubspaceBasis`,
  `Papers.arxiv_2405_04683.finrank_complexSubspace`.
- `Papers.arxiv_2405_04683.projKet`, `Papers.arxiv_2405_04683.InNullCone`,
  `Papers.arxiv_2405_04683.not_inNullCone_of_mem_basis`.
- `Papers.arxiv_2405_04683.idemComplexSubspace`,
  `Papers.arxiv_2405_04683.idemComplexSubspaceEquiv`,
  `Papers.arxiv_2405_04683.finrank_idemComplexSubspace`,
  `Papers.arxiv_2405_04683.directSum_idemComplexSubspace`,
  `Papers.arxiv_2405_04683.finrank_complex_module`.
- `Papers.arxiv_2405_04683.projKetBasis`,
  `Papers.arxiv_2405_04683.projKet_eq_zero_iff_other_basis`.
- `Papers.arxiv_2405_04683.projMatrix`,
  `Papers.arxiv_2405_04683.matrix_eq_sum_canonIdem_smul_projMatrix`,
  `Papers.arxiv_2405_04683.det_matrix_eq_sum_canonIdem`,
  `Papers.arxiv_2405_04683.projℂ_det_matrix`, `Papers.arxiv_2405_04683.IsSingularMatrix`,
  `Papers.arxiv_2405_04683.isSingularMatrix_iff_isZeroDivisor_det`,
  `Papers.arxiv_2405_04683.isUnit_matrix_iff_not_isSingularMatrix`,
  `Papers.arxiv_2405_04683.matrix_inv_eq_sum_canonIdem`.
- `Papers.arxiv_2405_04683.projOp`, `Papers.arxiv_2405_04683.projOpV`,
  `Papers.arxiv_2405_04683.commute_projKet_iff_mapsTo_complexSubspace`,
  `Papers.arxiv_2405_04683.mapsTo_complexSubspace_iff_forall_projOpV_eq`,
  `Papers.arxiv_2405_04683.range_le_complexSubspace_iff_eq_zero`,
  `Papers.arxiv_2405_04683.IsNullConeOp`, `Papers.arxiv_2405_04683.IsMulticomplexEigenpair`,
  `Papers.arxiv_2405_04683.projOpVAlgEquiv`, `Papers.arxiv_2405_04683.op_toMatrix_equiv`,
  `Papers.arxiv_2405_04683.projMatrix_toMatrix`,
  `Papers.arxiv_2405_04683.bicomplex_module_witness`.

## Source correspondence

`main.tex` (Section 4, lines 555–819):

- `\label{defV}`, `\label{ketproj}`, lines 558–620: `Papers.arxiv_2405_04683.card_basis_eq`,
  `Papers.arxiv_2405_04683.complexSubspace`, `Papers.arxiv_2405_04683.complexSubspaceBasis`,
  `Papers.arxiv_2405_04683.projKet`, `Papers.arxiv_2405_04683.InNullCone`,
  `Papers.arxiv_2405_04683.not_inNullCone_of_mem_basis`.
- `\label{thm : basesSubspaces : directSum}`, lines 622–686:
  `Papers.arxiv_2405_04683.idemComplexSubspace`,
  `Papers.arxiv_2405_04683.directSum_idemComplexSubspace`,
  `Papers.arxiv_2405_04683.finrank_complex_module`, `Papers.arxiv_2405_04683.projKetBasis`,
  `Papers.arxiv_2405_04683.projKet_eq_zero_iff_other_basis`.
- `\label{thm : inverseSingular}`, lines 688–740: `Papers.arxiv_2405_04683.projMatrix`,
  `Papers.arxiv_2405_04683.det_matrix_eq_sum_canonIdem`,
  `Papers.arxiv_2405_04683.IsSingularMatrix`,
  `Papers.arxiv_2405_04683.isUnit_matrix_iff_not_isSingularMatrix`,
  `Papers.arxiv_2405_04683.matrix_inv_eq_sum_canonIdem`.
- `\label{eq:PjA}`, `\label{eq : linearOp : projectedEigenval}`, lines 741–819:
  `Papers.arxiv_2405_04683.projOp`, `Papers.arxiv_2405_04683.projOpV`,
  `Papers.arxiv_2405_04683.commute_projKet_iff_mapsTo_complexSubspace`,
  `Papers.arxiv_2405_04683.mapsTo_complexSubspace_iff_forall_projOpV_eq`,
  `Papers.arxiv_2405_04683.range_le_complexSubspace_iff_eq_zero`,
  `Papers.arxiv_2405_04683.IsNullConeOp`, `Papers.arxiv_2405_04683.IsMulticomplexEigenpair`,
  `Papers.arxiv_2405_04683.projOpVAlgEquiv`, `Papers.arxiv_2405_04683.op_toMatrix_equiv`,
  `Papers.arxiv_2405_04683.projMatrix_toMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2405_04683

open Multicomplex

section RankInvariance

/-- Any two finite bases of a `Multicomplex ℝ (n + 1)`-module have the same cardinality. -/
theorem card_basis_eq {n : ℕ} {W ι₁ ι₂ : Type*} [AddCommGroup W]
    [Module (Multicomplex ℝ (n + 1)) W] [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ (Multicomplex ℝ (n + 1)) W)
    (b₂ : Module.Basis ι₂ (Multicomplex ℝ (n + 1)) W) :
    Fintype.card ι₁ = Fintype.card ι₂ := by
  rw [← Module.finrank_eq_card_basis b₁, ← Module.finrank_eq_card_basis b₂]

end RankInvariance

section ComplexSubspaceDef

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W]

/-- The complex subspace `V = span_ℂ { w_l }` associated with a basis `w` of `W`. -/
noncomputable def complexSubspace (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    Submodule ℂ W :=
  Submodule.span ℂ (Set.range w)

/-- Every basis vector `w l` lies in `complexSubspace w`. -/
theorem w_mem_complexSubspace (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (l : Fin m) :
    w l ∈ complexSubspace w :=
  Submodule.subset_span ⟨l, rfl⟩

/-- Membership characterization for `complexSubspace w`. -/
theorem mem_complexSubspace_iff (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (ψ : W) :
    ψ ∈ complexSubspace w ↔ ∃ z : Fin m → ℂ, ∑ l : Fin m, z l • w l = ψ := by
  rw [complexSubspace, Submodule.mem_span_range_iff_exists_fun ℂ]

end ComplexSubspaceDef

section BasesAndSubspaces

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]

private lemma complexToMulticomplex_smul_eq (z : ℂ) (x : W) :
    complexToMulticomplex n z • x = z • x := by
  change algebraMap ℂ (Multicomplex ℝ (n + 1)) z • x = z • x
  exact algebraMap_smul (Multicomplex ℝ (n + 1)) z x

private lemma complexToMulticomplex_mul_eq_smul (z : ℂ) (η : Multicomplex ℝ (n + 1)) :
    complexToMulticomplex n z * η = z • η := by
  apply (canonComplexEquiv n).injective
  funext i
  rw [← projℂ_apply, ← projℂ_apply, map_mul, map_smul, projℂ_complexToMulticomplex, smul_eq_mul]

private lemma repr_complex_smul (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (z : ℂ) (ψ : W) (l : Fin m) :
    w.repr (z • ψ) l = z • w.repr ψ l := by
  rw [← complexToMulticomplex_smul_eq (n := n) z ψ, map_smul, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, complexToMulticomplex_mul_eq_smul]

/-- Canonical `ℂ`-basis of `complexSubspace w` formed by the reference basis vectors `w l`. -/
noncomputable def complexSubspaceBasis
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    Module.Basis (Fin m) ℂ (complexSubspace w) :=
  Module.Basis.mk
    (v := fun l : Fin m ↦ (⟨w l, w_mem_complexSubspace w l⟩ : complexSubspace w))
    (by
      rw [Fintype.linearIndependent_iff]
      intro z hz l
      have hW : ∑ i : Fin m, complexToMulticomplex n (z i) • w i = 0 := by
        have hcoe := congrArg Subtype.val hz
        simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at hcoe
        simpa only [complexToMulticomplex_smul_eq] using hcoe
      have hcoord := Fintype.linearIndependent_iff.mp w.linearIndependent _ hW l
      exact complexToMulticomplex_injective n (hcoord.trans (map_zero _).symm))
    (by
      intro v _
      rcases (mem_complexSubspace_iff w v.1).mp v.2 with ⟨z, hz⟩
      rw [Submodule.mem_span_range_iff_exists_fun ℂ]
      refine ⟨z, Subtype.ext ?_⟩
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hz)

/-- Evaluation of `complexSubspaceBasis w l`. -/
theorem complexSubspaceBasis_apply (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (l : Fin m) :
    complexSubspaceBasis w l = ⟨w l, w_mem_complexSubspace w l⟩ := by
  simp [complexSubspaceBasis]

/-- Coercion of `complexSubspaceBasis w l` to `W` equals `w l`. -/
@[simp]
theorem coe_complexSubspaceBasis (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (l : Fin m) :
    (complexSubspaceBasis w l : W) = w l := by
  simp [complexSubspaceBasis_apply]

/-- The `ℂ`-dimension of `complexSubspace w` equals `m`. -/
theorem finrank_complexSubspace (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    Module.finrank ℂ (complexSubspace w) = m := by
  rw [Module.finrank_eq_card_basis (complexSubspaceBasis w), Fintype.card_fin]

/-- The `j`-th ket projector `P_j : W →ₗ[ℂ] complexSubspace w` sending `∑ l, η_l • w_l` to
`∑ l, projℂ n j η_l • w_l`. -/
noncomputable def projKet (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) : W →ₗ[ℂ] complexSubspace w where
  toFun ψ := ∑ l : Fin m, projℂ n j (w.repr ψ l) • complexSubspaceBasis w l
  map_add' ψ φ := by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z ψ := by
    simp only [repr_complex_smul, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- Sum formula for `projKet w j ψ` in `complexSubspace w`. -/
theorem projKet_eq_sum (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (ψ : W) :
    projKet w j ψ = ∑ l : Fin m, projℂ n j (w.repr ψ l) • complexSubspaceBasis w l :=
  rfl

/-- Explicit expansion of `(projKet w j ψ : W)` in the reference basis `w`. -/
theorem projKet_apply (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (ψ : W) :
    (projKet w j ψ : W) = ∑ l : Fin m, projℂ n j (w.repr ψ l) • w l := by
  rw [projKet_eq_sum]
  simp only [Submodule.coe_sum, SetLike.val_smul, coe_complexSubspaceBasis]

/-- Coordinates of `projKet w j ψ` in `complexSubspaceBasis w`. -/
@[simp]
theorem complexSubspaceBasis_repr_projKet
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (j : Fin (2 ^ n)) (ψ : W) (l : Fin m) :
    (complexSubspaceBasis w).repr (projKet w j ψ) l = projℂ n j (w.repr ψ l) := by
  rw [projKet_eq_sum, Module.Basis.repr_sum_self]

/-- `projKet w j` fixes each reference basis vector `w l`. -/
@[simp]
theorem projKet_basis (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (l : Fin m) :
    (projKet w j (w l) : W) = w l := by
  classical
  rw [projKet_apply]
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro i _ hil
    simp [hil.symm]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- `projKet w j` acts as the identity on elements of `complexSubspace w`. -/
@[simp]
theorem projKet_of_mem_complexSubspace
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (j : Fin (2 ^ n))
    (v : complexSubspace w) :
    projKet w j (v : W) = v := by
  apply (complexSubspaceBasis w).repr.injective
  ext l
  rw [complexSubspaceBasis_repr_projKet]
  have hv : (v : W) =
      ∑ i : Fin m, complexToMulticomplex n ((complexSubspaceBasis w).repr v i) • w i := by
    have hsum := congrArg Subtype.val ((complexSubspaceBasis w).sum_repr v)
    simp only [Submodule.coe_sum, SetLike.val_smul, coe_complexSubspaceBasis,
      ← complexToMulticomplex_smul_eq (n := n)] at hsum
    exact hsum.symm
  have hrep : w.repr (v : W) l = complexToMulticomplex n ((complexSubspaceBasis w).repr v l) := by
    rw [hv, w.repr_sum_self]
  rw [hrep, projℂ_complexToMulticomplex]

/-- `projKet w j` transforms multicomplex scalar multiplication via `projℂ n j`. -/
@[simp]
theorem projKet_smul (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (j : Fin (2 ^ n))
    (α : Multicomplex ℝ (n + 1)) (ψ : W) :
    projKet w j (α • ψ) = projℂ n j α • projKet w j ψ := by
  apply (complexSubspaceBasis w).repr.injective
  ext l
  simp only [complexSubspaceBasis_repr_projKet, map_smul, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, map_mul]

/-- Canonical idempotent reconstruction of any element `ψ : W` from its projected kets. -/
theorem sum_canonIdem_smul_projKet (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (ψ : W) :
    ∑ k : Fin (2 ^ n), canonIdem ℝ n k • (projKet w k ψ : W) = ψ := by
  simp_rw [projKet_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [← w.sum_repr ψ]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hterm : (∑ k : Fin (2 ^ n), canonIdem ℝ n k • (projℂ n k (w.repr ψ l) • w l)) =
      (∑ k : Fin (2 ^ n), projℂ n k (w.repr ψ l) • canonIdem ℝ n k) • w l := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_comm, smul_assoc]
  rw [hterm, ← canonIdem_repr]

/-- An element of `W` is uniquely determined by its `2 ^ n` ket projections. -/
theorem eq_of_forall_projKet_eq (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    {ψ φ : W} (h : ∀ k : Fin (2 ^ n), projKet w k ψ = projKet w k φ) :
    ψ = φ := by
  rw [← sum_canonIdem_smul_projKet w ψ, ← sum_canonIdem_smul_projKet w φ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h k]

/-- Evaluation of `projKet w j` on `canonIdem ℝ n k • (v : W)` for `v ∈ complexSubspace w`. -/
theorem projKet_canonIdem_smul (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j k : Fin (2 ^ n)) (v : complexSubspace w) :
    projKet w j (canonIdem ℝ n k • (v : W)) = if j = k then v else 0 := by
  simp only [projKet_smul, projℂ_canonIdem, projKet_of_mem_complexSubspace, ite_smul, one_smul,
    zero_smul]

/-- Multiplying `ψ` by `canonIdem ℝ n j` depends only on the `j`-th projected ket. -/
theorem canonIdem_smul_eq_canonIdem_smul_projKet
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (j : Fin (2 ^ n)) (ψ : W) :
    canonIdem ℝ n j • ψ = canonIdem ℝ n j • (projKet w j ψ : W) := by
  conv_lhs => rw [← sum_canonIdem_smul_projKet w ψ]
  rw [Finset.smul_sum]
  have hterm : ∀ k : Fin (2 ^ n),
      canonIdem ℝ n j • (canonIdem ℝ n k • (projKet w k ψ : W)) =
        if j = k then canonIdem ℝ n j • (projKet w j ψ : W) else 0 := by
    intro k
    rw [smul_smul, canonIdem_mul]
    split_ifs with hjk
    · subst hjk
      rfl
    · simp
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `projKet w j ψ = 0` holds iff `canonIdem ℝ n j • ψ = 0`. -/
theorem projKet_eq_zero_iff_canonIdem_smul_eq_zero
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (j : Fin (2 ^ n)) (ψ : W) :
    projKet w j ψ = 0 ↔ canonIdem ℝ n j • ψ = 0 := by
  constructor
  · intro h
    rw [canonIdem_smul_eq_canonIdem_smul_projKet w j ψ, h, ZeroMemClass.coe_zero, smul_zero]
  · intro h
    have hp := congrArg (projKet w j) h
    simp only [projKet_smul, projℂ_canonIdem, ↓reduceIte, one_smul, map_zero] at hp
    exact hp

/-- A ket `ψ : W` lies in the null cone if at least one of its ket projections vanishes. -/
def InNullCone (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (ψ : W) : Prop :=
  ∃ j : Fin (2 ^ n), projKet w j ψ = 0

/-- Membership in `InNullCone w` holds iff `canonIdem ℝ n j • ψ = 0` for some `j`. -/
theorem inNullCone_iff_exists_canonIdem_smul_eq_zero
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (ψ : W) :
    InNullCone w ψ ↔ ∃ j : Fin (2 ^ n), canonIdem ℝ n j • ψ = 0 := by
  simp [InNullCone, projKet_eq_zero_iff_canonIdem_smul_eq_zero]

/-- No element of any `Multicomplex ℝ (n + 1)`-basis of `W` belongs to the null cone. -/
theorem not_inNullCone_of_mem_basis {ι : Type*}
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (s : Module.Basis ι (Multicomplex ℝ (n + 1)) W) (p : ι) :
    ¬ InNullCone w (s p) := by
  rw [inNullCone_iff_exists_canonIdem_smul_eq_zero]
  rintro ⟨j, hj⟩
  have hrep := congrArg (fun x ↦ s.repr x p) hj
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at hrep
  exact canonIdem_ne_zero (R := ℝ) n j hrep

/-- The `k`-th idempotent complex subspace `ε_k V` of `W`. -/
noncomputable def idemComplexSubspace (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) : Submodule ℂ W :=
  (complexSubspace w).map
    ({ toFun := fun ψ ↦ canonIdem ℝ n k • ψ
       map_add' := fun _ _ ↦ smul_add _ _ _
       map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, smul_comm] } : W →ₗ[ℂ] W)

/-- Membership characterization for `idemComplexSubspace w k`. -/
theorem mem_idemComplexSubspace_iff (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) (ψ : W) :
    ψ ∈ idemComplexSubspace w k ↔ ∃ v ∈ complexSubspace w, canonIdem ℝ n k • v = ψ := by
  simp only [idemComplexSubspace, Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk]

/-- Canonical `ℂ`-linear equivalence between `complexSubspace w` and `idemComplexSubspace w k`. -/
noncomputable def idemComplexSubspaceEquiv
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (k : Fin (2 ^ n)) :
    complexSubspace w ≃ₗ[ℂ] idemComplexSubspace w k where
  toFun v := ⟨canonIdem ℝ n k • (v : W), (mem_idemComplexSubspace_iff w k _).mpr ⟨v.1, v.2, rfl⟩⟩
  invFun ψ := projKet w k (ψ : W)
  left_inv v := by
    dsimp only
    simpa only [↓reduceIte] using projKet_canonIdem_smul w k k v
  right_inv ψ := by
    apply Subtype.ext
    dsimp only
    rcases (mem_idemComplexSubspace_iff w k ψ.1).mp ψ.2 with ⟨v, hv, hveq⟩
    rw [← hveq]
    have hproj := projKet_canonIdem_smul w k k ⟨v, hv⟩
    simp only [↓reduceIte] at hproj
    rw [hproj]
  map_add' u v := by
    apply Subtype.ext
    simp only [Submodule.coe_add, smul_add]
  map_smul' z v := by
    apply Subtype.ext
    simp only [SetLike.val_smul, RingHom.id_apply]
    exact smul_comm _ _ _

/-- Evaluation of `idemComplexSubspaceEquiv w k` coerced to `W`. -/
@[simp]
theorem coe_idemComplexSubspaceEquiv (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) (v : complexSubspace w) :
    (idemComplexSubspaceEquiv w k v : W) = canonIdem ℝ n k • (v : W) :=
  rfl

/-- Inverse evaluation of `idemComplexSubspaceEquiv w k`. -/
@[simp]
theorem idemComplexSubspaceEquiv_symm_apply
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (k : Fin (2 ^ n))
    (ψ : idemComplexSubspace w k) :
    (idemComplexSubspaceEquiv w k).symm ψ = projKet w k (ψ : W) :=
  rfl

/-- Each `idemComplexSubspace w k` has `ℂ`-dimension `m`. -/
theorem finrank_idemComplexSubspace (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) :
    Module.finrank ℂ (idemComplexSubspace w k) = m := by
  rw [← (idemComplexSubspaceEquiv w k).finrank_eq, finrank_complexSubspace w]

private lemma directSum_sum_of {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Submodule ℂ W} (y : DirectSum ι fun k ↦ A k) :
    y = ∑ k : ι, DirectSum.of (fun i ↦ A i) k (y k) := by
  ext j
  rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j]
  · rw [DirectSum.of_eq_same]
  · intro k _ hkj
    rw [DirectSum.of_eq_of_ne _ _ _ hkj.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma coeAddMonoidHom_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Submodule ℂ W} (y : DirectSum ι fun k ↦ A k) :
    DirectSum.coeAddMonoidHom A y = ∑ k : ι, (y k : W) := by
  conv_lhs => rw [directSum_sum_of y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [DirectSum.coeAddMonoidHom_of]

/-- Internal direct-sum decomposition `W = ⨁ k : Fin (2 ^ n), ε_k V` over `ℂ`. -/
theorem directSum_idemComplexSubspace (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    DirectSum.IsInternal (idemComplexSubspace w) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply DirectSum.ext
    intro j
    rw [coeAddMonoidHom_eq_sum] at hx
    have hproj := congrArg (projKet w j) hx
    rw [map_sum, map_zero] at hproj
    have hterm : ∀ k : Fin (2 ^ n),
        projKet w j (x k : W) =
          if j = k then (idemComplexSubspaceEquiv w k).symm (x k) else 0 := by
      intro k
      rcases (mem_idemComplexSubspace_iff w k (x k : W)).mp (x k).2 with ⟨v, hv, hveq⟩
      have hsub : (idemComplexSubspaceEquiv w k).symm (x k) = ⟨v, hv⟩ := by
        rw [idemComplexSubspaceEquiv_symm_apply, ← hveq]
        simpa only [↓reduceIte] using projKet_canonIdem_smul w k k ⟨v, hv⟩
      rw [hsub, ← hveq]
      exact projKet_canonIdem_smul w j k ⟨v, hv⟩
    simp_rw [hterm] at hproj
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hproj
    exact (idemComplexSubspaceEquiv w j).symm.injective
      (hproj.trans (map_zero (idemComplexSubspaceEquiv w j).symm).symm)
  · intro ψ
    refine ⟨∑ k : Fin (2 ^ n),
      DirectSum.of (fun k ↦ idemComplexSubspace w k) k
        (idemComplexSubspaceEquiv w k (projKet w k ψ)), ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of, coe_idemComplexSubspaceEquiv]
    exact sum_canonIdem_smul_projKet w ψ

/-- The `ℂ`-dimension of an `m`-dimensional free `Multicomplex ℝ (n + 1)`-module `W` is
`2 ^ n * m`. -/
theorem finrank_complex_module (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    Module.finrank ℂ W = 2 ^ n * m := by
  let b := (directSum_idemComplexSubspace w).collectedBasis
    fun k ↦ (complexSubspaceBasis w).map (idemComplexSubspaceEquiv w k)
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul]

/-- Given a second `Multicomplex ℝ (n + 1)`-basis `s` of `W` and an index `j : Fin (2 ^ n)`,
the projected kets `{ projKet w j (s l) }` form a `ℂ`-basis of `complexSubspace w`. -/
noncomputable def projKetBasis (w s : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) :
    Module.Basis (Fin m) ℂ (complexSubspace w) :=
  Module.Basis.mk
    (v := fun l : Fin m ↦ projKet w j (s l))
    (by
      rw [Fintype.linearIndependent_iff]
      intro α hα l
      let β : Fin m → Multicomplex ℝ (n + 1) := fun i ↦ α i • canonIdem ℝ n j
      have hforall : ∀ k : Fin (2 ^ n),
          projKet w k (∑ i : Fin m, β i • s i) = 0 := by
        intro k
        rw [map_sum]
        simp_rw [projKet_smul]
        by_cases hkj : k = j
        · subst hkj
          have hcoef : ∀ i : Fin m, projℂ n k (β i) = α i := fun i ↦ by
            simp [β]
          simp_rw [hcoef]
          exact hα
        · have hcoef : ∀ i : Fin m, projℂ n k (β i) = 0 := fun i ↦ by
            simp [β, hkj]
          simp [hcoef]
      have hsum0 : ∑ i : Fin m, β i • s i = 0 :=
        eq_of_forall_projKet_eq w fun k ↦ (hforall k).trans (map_zero _).symm
      have hβl : β l = 0 := Fintype.linearIndependent_iff.mp s.linearIndependent β hsum0 l
      have hp := congrArg (projℂ n j) hβl
      simp only [β, map_smul, projℂ_canonIdem, ↓reduceIte, smul_eq_mul, mul_one, map_zero] at hp
      exact hp)
    (by
      intro φ _
      let ψ : W := canonIdem ℝ n j • (φ : W)
      have hψ : ∑ l : Fin m, s.repr ψ l • s l = ψ := s.sum_repr ψ
      have hφ : φ = ∑ l : Fin m, projℂ n j (s.repr ψ l) • projKet w j (s l) := by
        have hleft := projKet_canonIdem_smul w j j φ
        simp only [↓reduceIte] at hleft
        calc
          φ = projKet w j ψ := hleft.symm
          _ = projKet w j (∑ l : Fin m, s.repr ψ l • s l) := by rw [hψ]
          _ = ∑ l : Fin m, projℂ n j (s.repr ψ l) • projKet w j (s l) := by
            rw [map_sum]
            simp_rw [projKet_smul]
      rw [Submodule.mem_span_range_iff_exists_fun ℂ]
      exact ⟨fun l ↦ projℂ n j (s.repr ψ l), hφ.symm⟩)

/-- Evaluation of `projKetBasis w s j`. -/
@[simp]
theorem projKetBasis_apply (w s : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (l : Fin m) :
    projKetBasis w s j l = projKet w j (s l) := by
  simp [projKetBasis]

/-- Vanishing of the `j`-th ket projection is independent of the choice of reference basis. -/
theorem projKet_eq_zero_iff_other_basis {m' : ℕ}
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (s : Module.Basis (Fin m') (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (ψ : W) :
    projKet w j ψ = 0 ↔ projKet s j ψ = 0 := by
  rw [projKet_eq_zero_iff_canonIdem_smul_eq_zero, projKet_eq_zero_iff_canonIdem_smul_eq_zero]

end BasesAndSubspaces

section Matrices

variable {n m : ℕ}

private lemma canonIdem_mul_complexToMulticomplex (k : Fin (2 ^ n)) (z : ℂ) :
    canonIdem ℝ n k * complexToMulticomplex n z = z • canonIdem ℝ n k := by
  apply (canonComplexEquiv n).injective
  funext i
  rw [← projℂ_apply, ← projℂ_apply, map_mul, map_smul, projℂ_complexToMulticomplex, smul_eq_mul,
    mul_comm]

/-- The `k`-th complex component matrix `A_{\hat{k}} = P_k(A)` of a multicomplex matrix `A`. -/
noncomputable def projMatrix (n : ℕ) {m : ℕ} (k : Fin (2 ^ n))
    (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) : Matrix (Fin m) (Fin m) ℂ :=
  A.map (projℂ n k)

/-- Entrywise formula for `projMatrix`. -/
@[simp]
theorem projMatrix_apply (k : Fin (2 ^ n))
    (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) (i j : Fin m) :
    projMatrix n k A i j = projℂ n k (A i j) :=
  rfl

/-- `projMatrix n k` preserves addition. -/
@[simp]
theorem projMatrix_add (k : Fin (2 ^ n))
    (A B : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    projMatrix n k (A + B) = projMatrix n k A + projMatrix n k B := by
  ext i j
  simp

/-- `projMatrix n k` preserves subtraction. -/
@[simp]
theorem projMatrix_sub (k : Fin (2 ^ n))
    (A B : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    projMatrix n k (A - B) = projMatrix n k A - projMatrix n k B := by
  ext i j
  simp

/-- `projMatrix n k` preserves negation. -/
@[simp]
theorem projMatrix_neg (k : Fin (2 ^ n))
    (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    projMatrix n k (-A) = -projMatrix n k A := by
  ext i j
  simp

/-- `projMatrix n k` maps `0` to `0`. -/
@[simp]
theorem projMatrix_zero (k : Fin (2 ^ n)) :
    projMatrix n k (0 : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) = 0 := by
  ext i j
  simp

/-- `projMatrix n k` preserves matrix multiplication. -/
@[simp]
theorem projMatrix_mul (k : Fin (2 ^ n))
    (A B : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    projMatrix n k (A * B) = projMatrix n k A * projMatrix n k B := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- `projMatrix n k` maps the identity matrix to the identity matrix. -/
@[simp]
theorem projMatrix_one (k : Fin (2 ^ n)) :
    projMatrix n k (1 : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) = 1 := by
  ext i j
  simp [Matrix.one_apply, apply_ite]

/-- `projMatrix n k` respects multicomplex scalar multiplication via `projℂ n k`. -/
@[simp]
theorem projMatrix_smul (k : Fin (2 ^ n)) (α : Multicomplex ℝ (n + 1))
    (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    projMatrix n k (α • A) = projℂ n k α • projMatrix n k A := by
  ext i j
  simp

/-- `projMatrix n k` is `ℂ`-linear. -/
@[simp]
theorem projMatrix_complex_smul (k : Fin (2 ^ n)) (z : ℂ)
    (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    projMatrix n k (z • A) = z • projMatrix n k A := by
  ext i j
  simp

/-- `projMatrix n k` is a left inverse to entrywise `complexToMulticomplex n`. -/
@[simp]
theorem projMatrix_map_complexToMulticomplex (k : Fin (2 ^ n))
    (M : Matrix (Fin m) (Fin m) ℂ) :
    projMatrix n k (M.map (complexToMulticomplex n)) = M := by
  ext i j
  simp

/-- Canonical idempotent decomposition of any square multicomplex matrix. -/
theorem matrix_eq_sum_canonIdem_smul_projMatrix
    (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    A = ∑ k : Fin (2 ^ n),
      canonIdem ℝ n k • (projMatrix n k A).map (complexToMulticomplex n) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    projMatrix_apply, canonIdem_mul_complexToMulticomplex]
  exact canonIdem_repr n (A i j)

/-- Two multicomplex matrices with identical component projections are equal. -/
theorem eq_of_forall_projMatrix_eq {A B : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))}
    (h : ∀ k : Fin (2 ^ n), projMatrix n k A = projMatrix n k B) : A = B := by
  rw [matrix_eq_sum_canonIdem_smul_projMatrix A, matrix_eq_sum_canonIdem_smul_projMatrix B]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h k]

/-- The `k`-th complex projection of `A.det` equals `(projMatrix n k A).det`. -/
theorem projℂ_det_matrix (k : Fin (2 ^ n))
    (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    projℂ n k A.det = (projMatrix n k A).det :=
  (projℂ n k).map_det A

/-- Canonical idempotent decomposition of the determinant of a square multicomplex matrix. -/
theorem det_matrix_eq_sum_canonIdem (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    A.det = ∑ k : Fin (2 ^ n), (projMatrix n k A).det • canonIdem ℝ n k := by
  rw [canonIdem_repr n A.det]
  simp only [projℂ_det_matrix]

/-- `A.det = 0` holds iff `(projMatrix n k A).det = 0` for all `k : Fin (2 ^ n)`. -/
theorem det_matrix_eq_zero_iff (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    A.det = 0 ↔ ∀ k : Fin (2 ^ n), (projMatrix n k A).det = 0 := by
  constructor
  · intro h k
    rw [← projℂ_det_matrix, h, map_zero]
  · intro h
    rw [det_matrix_eq_sum_canonIdem]
    simp [h]

/-- A square multicomplex matrix is singular if its determinant lies in the null cone, i.e.
at least one component determinant `(projMatrix n k A).det` vanishes. -/
def IsSingularMatrix (n : ℕ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) : Prop :=
  ∃ k : Fin (2 ^ n), (projMatrix n k A).det = 0

/-- Characterization of `IsSingularMatrix`. -/
@[simp]
theorem isSingularMatrix_iff (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    IsSingularMatrix n A ↔ ∃ k : Fin (2 ^ n), (projMatrix n k A).det = 0 :=
  Iff.rfl

/-- A square multicomplex matrix is singular iff its determinant is a zero divisor (or `0`). -/
theorem isSingularMatrix_iff_isZeroDivisor_det
    (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    IsSingularMatrix n A ↔ ∃ ζ : Multicomplex ℝ (n + 1), ζ ≠ 0 ∧ A.det * ζ = 0 := by
  rw [isZeroDivisor_iff_exists_projℂ_eq_zero, isSingularMatrix_iff]
  simp_rw [projℂ_det_matrix]

/-- A square multicomplex matrix is invertible iff it is nonsingular. -/
theorem isUnit_matrix_iff_not_isSingularMatrix
    (A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))) :
    IsUnit A ↔ ¬ IsSingularMatrix n A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_forall_projℂ_ne_zero, isSingularMatrix_iff]
  simp_rw [projℂ_det_matrix]
  push Not
  rfl

/-- Explicit canonical idempotent inverse formula for any nonsingular multicomplex matrix. -/
theorem matrix_inv_eq_sum_canonIdem
    {A : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1))} (hA : ¬ IsSingularMatrix n A) :
    A⁻¹ = ∑ k : Fin (2 ^ n),
      canonIdem ℝ n k • (projMatrix n k A)⁻¹.map (complexToMulticomplex n) := by
  let B : Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1)) :=
    ∑ k : Fin (2 ^ n), canonIdem ℝ n k • (projMatrix n k A)⁻¹.map (complexToMulticomplex n)
  have hmul : B * A = 1 := by
    apply eq_of_forall_projMatrix_eq
    intro j
    rw [projMatrix_mul, projMatrix_one]
    have hB : projMatrix n j B = (projMatrix n j A)⁻¹ := by
      ext a b
      rw [projMatrix_apply]
      simp only [B, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum,
        map_mul, projℂ_canonIdem, projℂ_complexToMulticomplex, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdet : IsUnit (projMatrix n j A).det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      exact hA ⟨j, h0⟩
    rw [hB, Matrix.nonsing_inv_mul _ hdet]
  exact Matrix.inv_eq_left_inv hmul

end Matrices

section LinearOperators

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]

/-- The `j`-th projected linear operator `A_{\hat{j}} : W →ₗ[ℂ] complexSubspace w`, defined by
`P_j ∘ A`. -/
noncomputable def projOp (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (A : W →ₗ[Multicomplex ℝ (n + 1)] W) : W →ₗ[ℂ] complexSubspace w :=
  (projKet w j).comp (A.restrictScalars ℂ)

/-- Restriction of `projOp w j A` to an endomorphism of `complexSubspace w`. -/
noncomputable def projOpV (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    complexSubspace w →ₗ[ℂ] complexSubspace w :=
  (projOp w j A).comp (complexSubspace w).subtype

/-- Evaluation of `projOp w j A`. -/
theorem projOp_apply (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (A : W →ₗ[Multicomplex ℝ (n + 1)] W) (ψ : W) :
    projOp w j A ψ = projKet w j (A ψ) :=
  rfl

/-- Evaluation of `projOpV w j A`. -/
theorem projOpV_apply (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (A : W →ₗ[Multicomplex ℝ (n + 1)] W) (v : complexSubspace w) :
    projOpV w j A v = projKet w j (A (v : W)) :=
  rfl

/-- `projOp w j A` depends only on the `j`-th ket projection `projKet w j ψ`. -/
@[simp]
theorem projOp_apply_projKet (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (A : W →ₗ[Multicomplex ℝ (n + 1)] W) (ψ : W) :
    projOp w j A (projKet w j ψ : W) = projOp w j A ψ := by
  rw [projOp_apply, projOp_apply]
  have hidem : canonIdem ℝ n j • A ψ = canonIdem ℝ n j • A (projKet w j ψ : W) := by
    rw [← A.map_smul, ← A.map_smul, canonIdem_smul_eq_canonIdem_smul_projKet w j ψ]
  have hp := congrArg (projKet w j) hidem
  simp only [projKet_smul, projℂ_canonIdem, ↓reduceIte, one_smul] at hp
  exact hp.symm

/-- `projOp w j A ψ` equals `projOpV w j A (projKet w j ψ)`. -/
theorem projOp_apply_eq_projOpV_projKet (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (A : W →ₗ[Multicomplex ℝ (n + 1)] W) (ψ : W) :
    projOp w j A ψ = projOpV w j A (projKet w j ψ) := by
  rw [← projOp_apply_projKet w j A ψ]
  rfl

/-- `A` commutes with `projKet w j` if and only if `A` maps `complexSubspace w` into itself. -/
theorem commute_projKet_iff_mapsTo_complexSubspace
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (j : Fin (2 ^ n))
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    (∀ ψ : W, (projOp w j A ψ : W) = A (projKet w j ψ : W)) ↔
      (∀ v ∈ complexSubspace w, A v ∈ complexSubspace w) := by
  constructor
  · intro h v hv
    have heq := h v
    have hvproj : (projKet w j v : W) = v :=
      congrArg Subtype.val (projKet_of_mem_complexSubspace w j ⟨v, hv⟩)
    rw [hvproj] at heq
    rw [← heq]
    exact (projOp w j A v).2
  · intro h ψ
    rw [← projOp_apply_projKet w j A ψ, projOp_apply]
    have hmem : A (projKet w j ψ : W) ∈ complexSubspace w := h _ (projKet w j ψ).2
    exact congrArg Subtype.val (projKet_of_mem_complexSubspace w j ⟨_, hmem⟩)

/-- `A` maps `complexSubspace w` into itself iff all projected operators `projOpV w k A` on
`complexSubspace w` coincide. -/
theorem mapsTo_complexSubspace_iff_forall_projOpV_eq
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) (j : Fin (2 ^ n))
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    (∀ v ∈ complexSubspace w, A v ∈ complexSubspace w) ↔
      ∀ k : Fin (2 ^ n), projOpV w k A = projOpV w j A := by
  constructor
  · intro h k
    ext1 v
    rw [projOpV_apply, projOpV_apply]
    have hmem : A (v : W) ∈ complexSubspace w := h v.1 v.2
    rw [projKet_of_mem_complexSubspace w k ⟨_, hmem⟩,
      projKet_of_mem_complexSubspace w j ⟨_, hmem⟩]
  · intro h v hv
    have hrec : A v = ∑ k : Fin (2 ^ n), canonIdem ℝ n k • (projKet w k (A v) : W) :=
      (sum_canonIdem_smul_projKet w (A v)).symm
    have hstep : ∀ k : Fin (2 ^ n),
        projKet w k (A v) = projOpV w j A ⟨v, hv⟩ := fun k ↦ by
      change projOpV w k A ⟨v, hv⟩ = projOpV w j A ⟨v, hv⟩
      rw [h k]
    simp_rw [hstep, ← Finset.sum_smul, sum_canonIdem, one_smul] at hrec
    rw [hrec]
    exact (projOpV w j A ⟨v, hv⟩).2

end LinearOperators

section RangeSubspace

/-- For `n ≥ 1` (`Multicomplex ℝ (n + 2)`), a multicomplex linear operator maps all of `W` into
`complexSubspace w` if and only if it is the zero operator. -/
theorem range_le_complexSubspace_iff_eq_zero {n m : ℕ} {W : Type*} [AddCommGroup W]
    [Module (Multicomplex ℝ (n + 2)) W] [Module ℂ W]
    [IsScalarTower ℂ (Multicomplex ℝ (n + 2)) W]
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 2)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 2)] W) :
    (∀ ψ : W, A ψ ∈ complexSubspace w) ↔ A = 0 := by
  constructor
  · intro h
    ext ψ
    rw [LinearMap.zero_apply]
    apply eq_of_forall_projKet_eq w
    intro k
    rw [map_zero]
    let k0 : Fin (2 ^ (n + 1)) := ⟨0, Nat.two_pow_pos _⟩
    let k1 : Fin (2 ^ (n + 1)) := ⟨1, Nat.one_lt_two_pow (Nat.succ_ne_zero n)⟩
    let k' : Fin (2 ^ (n + 1)) := if k = k0 then k1 else k0
    have hne : k' ≠ k := by
      dsimp only [k']
      split_ifs with hk
      · subst hk
        intro heq
        have hv := congrArg Fin.val heq
        norm_num [k0, k1] at hv
      · exact Ne.symm hk
    have hmem : A (canonIdem ℝ (n + 1) k • ψ) ∈ complexSubspace w := h _
    have hpk := projKet_of_mem_complexSubspace w k ⟨_, hmem⟩
    have hpk' := projKet_of_mem_complexSubspace w k' ⟨_, hmem⟩
    have heq : projKet w k (A (canonIdem ℝ (n + 1) k • ψ)) =
        projKet w k' (A (canonIdem ℝ (n + 1) k • ψ)) :=
      hpk.trans hpk'.symm
    simp only [A.map_smul, projKet_smul, projℂ_canonIdem, ↓reduceIte, one_smul,
      hne, zero_smul] at heq
    exact heq
  · rintro rfl ψ
    rw [LinearMap.zero_apply]
    exact (complexSubspace w).zero_mem

end RangeSubspace

section LinearOperators

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]
  [Module ℂ W] [IsScalarTower ℂ (Multicomplex ℝ (n + 1)) W]

/-- A multicomplex linear operator `A` belongs to the null cone if at least one projected
operator `projOp w j A` vanishes. -/
def IsNullConeOp (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) : Prop :=
  ∃ j : Fin (2 ^ n), projOp w j A = 0

/-- Characterization of `IsNullConeOp` in terms of `projOpV`. -/
theorem isNullConeOp_iff_projOpV (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    IsNullConeOp w A ↔ ∃ j : Fin (2 ^ n), projOpV w j A = 0 := by
  refine exists_congr fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext1 v
    rw [projOpV_apply, ← projOp_apply, h, LinearMap.zero_apply, LinearMap.zero_apply]
  · ext ψ
    rw [projOp_apply_eq_projOpV_projKet, h, LinearMap.zero_apply, LinearMap.zero_apply]

/-- Characterization of `IsNullConeOp` via multiplication by canonical idempotents. -/
theorem isNullConeOp_iff_canonIdem_smul
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    IsNullConeOp w A ↔ ∃ j : Fin (2 ^ n), canonIdem ℝ n j • A = 0 := by
  refine exists_congr fun j ↦ ?_
  constructor
  · intro h
    ext1 ψ
    rw [LinearMap.smul_apply, LinearMap.zero_apply,
      ← projKet_eq_zero_iff_canonIdem_smul_eq_zero w j]
    exact congrArg (fun f : W →ₗ[ℂ] complexSubspace w ↦ f ψ) h
  · intro h
    ext1 ψ
    rw [projOp_apply, LinearMap.zero_apply, projKet_eq_zero_iff_canonIdem_smul_eq_zero]
    exact congrArg (fun f : W →ₗ[Multicomplex ℝ (n + 1)] W ↦ f ψ) h

/-- A multicomplex eigenpair `(μ, ψ)` for `A` requires `ψ` not to lie in the null cone and
`A ψ = μ • ψ`. -/
def IsMulticomplexEigenpair (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) (μ : Multicomplex ℝ (n + 1)) (ψ : W) : Prop :=
  ¬ InNullCone w ψ ∧ A ψ = μ • ψ

/-- Each ket projection of a multicomplex eigenket is nonzero. -/
theorem projKet_ne_zero_of_isMulticomplexEigenpair
    {w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W}
    {A : W →ₗ[Multicomplex ℝ (n + 1)] W} {μ : Multicomplex ℝ (n + 1)} {ψ : W}
    (h : IsMulticomplexEigenpair w A μ ψ) (j : Fin (2 ^ n)) :
    projKet w j ψ ≠ 0 :=
  fun hj ↦ h.1 ⟨j, hj⟩

/-- Projected eigenvalue equation:
`A_{\hat{j}} |ψ\rangle_{\hat{j}} = P_j(μ) |ψ\rangle_{\hat{j}}`. -/
theorem projOpV_apply_of_isMulticomplexEigenpair
    {w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W}
    {A : W →ₗ[Multicomplex ℝ (n + 1)] W} {μ : Multicomplex ℝ (n + 1)} {ψ : W}
    (h : IsMulticomplexEigenpair w A μ ψ) (j : Fin (2 ^ n)) :
    projOpV w j A (projKet w j ψ) = projℂ n j μ • projKet w j ψ := by
  rw [← projOp_apply_eq_projOpV_projKet, projOp_apply, h.2, projKet_smul]

/-- Characterization of `IsMulticomplexEigenpair` in terms of all `2 ^ n` projected eigenpairs. -/
theorem isMulticomplexEigenpair_iff
    (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) (μ : Multicomplex ℝ (n + 1)) (ψ : W) :
    IsMulticomplexEigenpair w A μ ψ ↔
      ∀ j : Fin (2 ^ n),
        projKet w j ψ ≠ 0 ∧ projOpV w j A (projKet w j ψ) = projℂ n j μ • projKet w j ψ := by
  constructor
  · intro h j
    exact ⟨projKet_ne_zero_of_isMulticomplexEigenpair h j,
      projOpV_apply_of_isMulticomplexEigenpair h j⟩
  · intro h
    refine ⟨fun ⟨j, hj⟩ ↦ (h j).1 hj, ?_⟩
    apply eq_of_forall_projKet_eq w
    intro j
    rw [projKet_smul, ← projOp_apply, projOp_apply_eq_projOpV_projKet]
    exact (h j).2

/-- `projOp w j` preserves addition of operators. -/
@[simp]
theorem projOp_add (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (A B : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    projOp w j (A + B) = projOp w j A + projOp w j B := by
  ext1 ψ
  simp [projOp_apply]

/-- `projOp w j` sends `0` to `0`. -/
@[simp]
theorem projOp_zero (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) :
    projOp w j (0 : W →ₗ[Multicomplex ℝ (n + 1)] W) = 0 := by
  ext1 ψ
  simp [projOp_apply]

/-- `projOp w j` sends composition `A.comp B` to `(projOpV w j A).comp (projOp w j B)`. -/
@[simp]
theorem projOp_comp (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (A B : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    projOp w j (A.comp B) = (projOpV w j A).comp (projOp w j B) := by
  ext1 ψ
  rw [LinearMap.comp_apply, projOp_apply, LinearMap.comp_apply, projOp_apply,
    ← projOp_apply_eq_projOpV_projKet, projOp_apply]

/-- `projOpV w j` preserves addition of operators. -/
@[simp]
theorem projOpV_add (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (A B : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    projOpV w j (A + B) = projOpV w j A + projOpV w j B := by
  ext1 v
  simp [projOpV_apply]

/-- `projOpV w j` sends `0` to `0`. -/
@[simp]
theorem projOpV_zero (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) :
    projOpV w j (0 : W →ₗ[Multicomplex ℝ (n + 1)] W) = 0 := by
  ext1 v
  simp [projOpV_apply]

/-- `projOpV w j` sends `1` (`LinearMap.id`) to `1`. -/
@[simp]
theorem projOpV_one (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) :
    projOpV w j (1 : W →ₗ[Multicomplex ℝ (n + 1)] W) = 1 := by
  ext1 v
  simp [projOpV_apply]

/-- `projOpV w j` preserves operator composition. -/
@[simp]
theorem projOpV_comp (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (A B : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    projOpV w j (A.comp B) = (projOpV w j A).comp (projOpV w j B) := by
  ext1 v
  rw [LinearMap.comp_apply, projOpV_apply, LinearMap.comp_apply,
    ← projOp_apply w j A (B (v : W)), ← projOp_apply_projKet w j A (B (v : W)), projOp_apply]
  rfl

/-- `projOpV w j` preserves operator multiplication in `Module.End`. -/
@[simp]
theorem projOpV_mul (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (j : Fin (2 ^ n)) (A B : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    projOpV w j (A * B) = projOpV w j A * projOpV w j B :=
  projOpV_comp w j A B

/-- Canonical `ℂ`-algebra isomorphism identifying `Multicomplex ℝ (n + 1)`-linear endomorphisms
of `W` with `2 ^ n`-tuples of `ℂ`-linear endomorphisms of `complexSubspace w`. -/
noncomputable def projOpVAlgEquiv (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    (W →ₗ[Multicomplex ℝ (n + 1)] W) ≃ₐ[ℂ]
      (Fin (2 ^ n) → (complexSubspace w →ₗ[ℂ] complexSubspace w)) where
  toFun A j := projOpV w j A
  invFun F :=
    { toFun := fun ψ ↦ ∑ k : Fin (2 ^ n), canonIdem ℝ n k • (F k (projKet w k ψ) : W)
      map_add' := fun ψ φ ↦ by
        simp only [map_add, Submodule.coe_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun α ψ ↦ by
        simp only [RingHom.id_apply, projKet_smul, map_smul, SetLike.val_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, mul_canonIdem_eq_projℂ_smul, smul_assoc, smul_comm] }
  left_inv A := by
    ext ψ
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ k : Fin (2 ^ n),
        (projOpV w k A (projKet w k ψ) : W) = (projKet w k (A ψ) : W) := fun k ↦ by
      rw [← projOp_apply_eq_projOpV_projKet, projOp_apply]
    simp_rw [hterm]
    exact sum_canonIdem_smul_projKet w (A ψ)
  right_inv F := by
    funext j
    ext1 v
    dsimp only [projOpV_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    have hterm : ∀ k : Fin (2 ^ n),
        projKet w j (canonIdem ℝ n k • (F k (projKet w k (v : W)) : W)) =
          if j = k then F k v else 0 := fun k ↦ by
      rw [projKet_of_mem_complexSubspace, projKet_canonIdem_smul]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  map_mul' A B := by
    funext j
    exact projOpV_mul w j A B
  map_add' A B := by
    funext j
    exact projOpV_add w j A B
  commutes' z := by
    funext j
    ext1 v
    rw [projOpV_apply, Module.algebraMap_end_apply, map_smul, projKet_of_mem_complexSubspace,
      Pi.algebraMap_apply, Module.algebraMap_end_apply]

/-- Evaluation of `projOpVAlgEquiv w A`. -/
@[simp]
theorem projOpVAlgEquiv_apply (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) (j : Fin (2 ^ n)) :
    projOpVAlgEquiv w A j = projOpV w j A :=
  rfl

/-- Inverse evaluation of `projOpVAlgEquiv w`. -/
@[simp]
theorem projOpVAlgEquiv_symm_apply (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (F : Fin (2 ^ n) → (complexSubspace w →ₗ[ℂ] complexSubspace w)) (ψ : W) :
    (projOpVAlgEquiv w).symm F ψ =
      ∑ k : Fin (2 ^ n), canonIdem ℝ n k • (F k (projKet w k ψ) : W) :=
  rfl

/-- The `k`-th complex projection of the matrix of `A` in basis `w` equals the matrix of the
projected operator `projOpV w k A` in `complexSubspaceBasis w`. -/
theorem projMatrix_toMatrix (w : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (k : Fin (2 ^ n)) (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    projMatrix n k (LinearMap.toMatrix w w A) =
      LinearMap.toMatrix (complexSubspaceBasis w) (complexSubspaceBasis w) (projOpV w k A) := by
  ext i j
  rw [projMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, projOpV_apply,
    coe_complexSubspaceBasis, complexSubspaceBasis_repr_projKet]

end LinearOperators

section OperatorMatrices

variable {n m : ℕ} {W : Type*} [AddCommGroup W] [Module (Multicomplex ℝ (n + 1)) W]

/-- Representation of `Multicomplex ℝ (n + 1)`-linear operators on `W` as square matrices over
`Multicomplex ℝ (n + 1)` via `LinearMap.toMatrixAlgEquiv`. -/
@[nolint defsWithUnderscore]
noncomputable def op_toMatrix_equiv (s : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W) :
    (W →ₗ[Multicomplex ℝ (n + 1)] W) ≃ₐ[Multicomplex ℝ (n + 1)]
      Matrix (Fin m) (Fin m) (Multicomplex ℝ (n + 1)) :=
  LinearMap.toMatrixAlgEquiv s

/-- Evaluation of `op_toMatrix_equiv s` agrees with `LinearMap.toMatrix s s`. -/
theorem op_toMatrix_equiv_apply (s : Module.Basis (Fin m) (Multicomplex ℝ (n + 1)) W)
    (A : W →ₗ[Multicomplex ℝ (n + 1)] W) :
    op_toMatrix_equiv s A = LinearMap.toMatrix s s A :=
  rfl

end OperatorMatrices

section Witness

/-- Non-degenerate concrete bicomplex rank-2 module witness on `W = (Fin 2 → Multicomplex ℝ 2)`
with standard basis `w₀ = Pi.basisFun (Multicomplex ℝ 2) (Fin 2)`, exercising basis cardinality
invariance, `complexSubspace`, `directSum_idemComplexSubspace`, `projKetBasis`, null cones,
singular and nonsingular matrices, the repaired operator commutation/invariance theorem,
multicomplex eigenpairs, and matrix projection compatibility. -/
theorem bicomplex_module_witness :
    let W := Fin 2 → Multicomplex ℝ 2
    let w₀ : Module.Basis (Fin 2) (Multicomplex ℝ 2) W := Pi.basisFun (Multicomplex ℝ 2) (Fin 2)
    let u₀ : Multicomplex ℝ 2 := unit ℝ 2 0
    let u₁ : Multicomplex ℝ 2 := unit ℝ 2 1
    let M_sing : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2) :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then canonIdem ℝ 1 0 else 0
    let M_reg : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2) :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 + u₁
        else if i = 0 ∧ j = 1 then u₁
        else if i = 1 ∧ j = 1 then u₀ else 0
    let A : W →ₗ[Multicomplex ℝ 2] W := (op_toMatrix_equiv w₀).symm M_reg
    let B : W →ₗ[Multicomplex ℝ 2] W := (op_toMatrix_equiv w₀).symm M_sing
    Module.finrank ℂ (complexSubspace w₀) = 2 ∧
      Module.finrank ℂ W = 4 ∧
      (∃ s : Module.Basis (Fin 2) (Multicomplex ℝ 2) W,
        s 0 ≠ w₀ 0 ∧ ¬ InNullCone w₀ (s 0) ∧
          Fintype.card (Fin 2) = Fintype.card (Fin 2) ∧
          (projKetBasis w₀ s 0) 0 = projKet w₀ 0 (s 0)) ∧
      (∃ ψ : W, ψ ≠ 0 ∧ InNullCone w₀ ψ) ∧
      (M_sing.det ≠ 0 ∧ IsSingularMatrix 1 M_sing ∧ ¬ IsUnit M_sing) ∧
      (¬ IsSingularMatrix 1 M_reg ∧ IsUnit M_reg ∧
        M_reg⁻¹ * M_reg = 1 ∧
        projMatrix 1 0 (LinearMap.toMatrix w₀ w₀ A) =
          LinearMap.toMatrix (complexSubspaceBasis w₀) (complexSubspaceBasis w₀)
            (projOpV w₀ 0 A)) ∧
      ((∀ ψ : W, (projOp w₀ 0 LinearMap.id ψ : W) =
          (LinearMap.id : W →ₗ[Multicomplex ℝ 2] W) (projKet w₀ 0 ψ : W)) ∧
        (∀ v ∈ complexSubspace w₀, (LinearMap.id : W →ₗ[Multicomplex ℝ 2] W) v ∈
          complexSubspace w₀) ∧
        (∃ ψ : W, (LinearMap.id : W →ₗ[Multicomplex ℝ 2] W) ψ ∉ complexSubspace w₀)) ∧
      (IsNullConeOp w₀ B ∧ B ≠ 0) ∧
      (¬ IsNullConeOp w₀ A ∧ IsMulticomplexEigenpair w₀ A (1 + u₁) (w₀ 0) ∧
        projOpV w₀ 0 A (projKet w₀ 0 (w₀ 0)) = projℂ 1 0 (1 + u₁) • projKet w₀ 0 (w₀ 0)) := by
  intro W w₀ u₀ u₁ M_sing M_reg A B
  have hfin_V : Module.finrank ℂ (complexSubspace w₀) = 2 := finrank_complexSubspace w₀
  have hfin_W : Module.finrank ℂ W = 4 := by
    rw [finrank_complex_module w₀]
    norm_num
  -- Second non-trivial basis via an invertible upper-triangular multicomplex automorphism
  let e : W ≃ₗ[Multicomplex ℝ 2] W :=
    { toFun := fun f i ↦ if i = 0 then f 0 + u₁ * f 1 else u₀ * f 1
      invFun := fun g i ↦ if i = 0 then g 0 - u₁ * (-u₀ * g 1) else -u₀ * g 1
      left_inv := fun f ↦ by
        funext i
        have hu0 : u₀ * u₀ = -1 := unit_mul_unit 2 0
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [↓reduceIte, Fin.isValue, one_ne_zero]
          calc
            f 0 + u₁ * f 1 - u₁ * (-u₀ * (u₀ * f 1))
                = f 0 + u₁ * f 1 + u₁ * ((u₀ * u₀) * f 1) := by ring
            _ = f 0 := by rw [hu0]; ring
        · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
          calc
            -u₀ * (u₀ * f 1) = -(u₀ * u₀) * f 1 := by ring
            _ = f 1 := by rw [hu0]; ring
      right_inv := fun g ↦ by
        funext i
        have hu0 : u₀ * u₀ = -1 := unit_mul_unit 2 0
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [↓reduceIte, Fin.isValue, one_ne_zero]
          ring
        · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
          calc
            u₀ * (-u₀ * g 1) = -(u₀ * u₀) * g 1 := by ring
            _ = g 1 := by rw [hu0]; ring
      map_add' := fun f g ↦ by
        funext i
        dsimp only [W]
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp only [↓reduceIte, Fin.isValue, one_ne_zero, Pi.add_apply] <;> ring
      map_smul' := fun α f ↦ by
        funext i
        dsimp only [W]
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp only [↓reduceIte, Fin.isValue, one_ne_zero, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply] <;> ring }
  let s : Module.Basis (Fin 2) (Multicomplex ℝ 2) W := w₀.map e
  let s' : Module.Basis (Fin 2) (Multicomplex ℝ 2) W := s.reindex (Equiv.swap 0 1)
  have hs'_basis :
      s' 0 ≠ w₀ 0 ∧ ¬ InNullCone w₀ (s' 0) ∧
        Fintype.card (Fin 2) = Fintype.card (Fin 2) ∧
        (projKetBasis w₀ s' 0) 0 = projKet w₀ 0 (s' 0) := by
    have hs'0 : s' 0 = e (w₀ 1) := by
      simp [s', s]
    have hne : s' 0 ≠ w₀ 0 := by
      intro heq
      have h1 := congrFun heq 1
      rw [hs'0] at h1
      have hval : (e (w₀ 1)) 1 = u₀ := by
        dsimp only [e, w₀, W]
        simp
      have hw01 : w₀ 0 1 = 0 := by
        dsimp only [w₀, W]
        simp
      rw [hval, hw01] at h1
      have hu : IsUnit u₀ := isUnit_unit (R := ℝ) 2 0
      rw [h1] at hu
      exact not_isUnit_zero hu
    refine ⟨hne, not_inNullCone_of_mem_basis w₀ s' 0, card_basis_eq w₀ s',
      projKetBasis_apply w₀ s' 0 0⟩
  -- Null cone vector witness
  let ψ_nc : W := fun i ↦ if i = 0 then canonIdem ℝ 1 0 else 0
  have hnc_ne : ψ_nc ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp only [ψ_nc, ↓reduceIte] at h00
    exact canonIdem_ne_zero (R := ℝ) 1 0 h00
  have hnc_in : InNullCone w₀ ψ_nc := by
    rw [inNullCone_iff_exists_canonIdem_smul_eq_zero]
    refine ⟨1, ?_⟩
    funext i
    rw [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    dsimp only [ψ_nc]
    split_ifs
    · exact canonIdem_mul_of_ne 1 (by decide : (1 : Fin 2) ≠ 0)
    · exact mul_zero _
  -- Singular matrix witness
  have hMsing_det : M_sing.det = canonIdem ℝ 1 0 := by
    rw [Matrix.det_fin_two]
    simp [M_sing]
  have hMsing_det_ne : M_sing.det ≠ 0 := by
    rw [hMsing_det]
    exact canonIdem_ne_zero (R := ℝ) 1 0
  have hMsing_sing : IsSingularMatrix 1 M_sing := by
    refine ⟨1, ?_⟩
    rw [← projℂ_det_matrix, hMsing_det, projℂ_canonIdem]
    simp
  have hMsing_nunit : ¬ IsUnit M_sing :=
    fun hu ↦ ((isUnit_matrix_iff_not_isSingularMatrix M_sing).mp hu) hMsing_sing
  -- Regular matrix witness
  have hMreg_det : M_reg.det = (1 + u₁) * u₀ := by
    rw [Matrix.det_fin_two]
    simp [M_reg]
  have hproj_u0 : ∀ k : Fin 2, projℂ 1 k u₀ ≠ 0 := fun k h0 ↦ by
    have hsq : projℂ 1 k (u₀ * u₀) = 0 := by rw [map_mul, h0, zero_mul]
    have hu0 : u₀ * u₀ = -1 := unit_mul_unit 2 0
    rw [hu0, map_neg, map_one] at hsq
    exact neg_ne_zero.mpr one_ne_zero hsq
  have hproj_u1_plus_1 : ∀ k : Fin 2, projℂ 1 k (1 + u₁) ≠ 0 := fun k h0 ↦ by
    have h1 : projℂ 1 k u₁ = -1 := by
      rw [map_add, map_one] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hsq : projℂ 1 k (u₁ * u₁) = 1 := by rw [map_mul, h1, neg_one_mul, neg_neg]
    have hu1 : u₁ * u₁ = -1 := unit_mul_unit 2 1
    rw [hu1, map_neg, map_one] at hsq
    norm_num at hsq
  have hMreg_nsing : ¬ IsSingularMatrix 1 M_reg := by
    rintro ⟨k, hk⟩
    rw [← projℂ_det_matrix, hMreg_det, map_mul, mul_eq_zero] at hk
    rcases hk with h1 | h0
    · exact hproj_u1_plus_1 k h1
    · exact hproj_u0 k h0
  have hMreg_unit : IsUnit M_reg :=
    (isUnit_matrix_iff_not_isSingularMatrix M_reg).mpr hMreg_nsing
  have hMreg_inv : M_reg⁻¹ * M_reg = 1 := by
    have hdet : IsUnit M_reg.det := (Matrix.isUnit_iff_isUnit_det M_reg).mp hMreg_unit
    exact Matrix.nonsing_inv_mul M_reg hdet
  have hmat_proj : projMatrix 1 0 (LinearMap.toMatrix w₀ w₀ A) =
      LinearMap.toMatrix (complexSubspaceBasis w₀) (complexSubspaceBasis w₀) (projOpV w₀ 0 A) :=
    projMatrix_toMatrix w₀ 0 A
  -- Repaired §4.3 theorem witness on `LinearMap.id`
  let idW : W →ₗ[Multicomplex ℝ 2] W := LinearMap.id
  have hid_invar : ∀ v ∈ complexSubspace w₀, idW v ∈ complexSubspace w₀ :=
    fun v hv ↦ hv
  have hid_comm : ∀ ψ : W, (projOp w₀ 0 idW ψ : W) = idW (projKet w₀ 0 ψ : W) :=
    (commute_projKet_iff_mapsTo_complexSubspace w₀ 0 idW).mpr hid_invar
  have hid_not_sub : ∃ ψ : W, idW ψ ∉ complexSubspace w₀ := by
    refine ⟨canonIdem ℝ 1 0 • w₀ 0, ?_⟩
    rw [LinearMap.id_apply]
    intro hmem
    have h0 := projKet_of_mem_complexSubspace w₀ 0 ⟨_, hmem⟩
    have h1 := projKet_of_mem_complexSubspace w₀ 1 ⟨_, hmem⟩
    have heq := h0.trans h1.symm
    simp only [projKet_smul, projℂ_canonIdem, Fin.isValue, ↓reduceIte, one_smul, one_ne_zero,
      zero_smul] at heq
    have hcoe := congrArg Subtype.val heq
    rw [projKet_basis, ZeroMemClass.coe_zero] at hcoe
    exact w₀.linearIndependent.ne_zero 0 hcoe
  -- Null cone operator and regular eigenpair witness
  have hB_nc : IsNullConeOp w₀ B := by
    rw [isNullConeOp_iff_canonIdem_smul]
    refine ⟨1, ?_⟩
    apply (op_toMatrix_equiv w₀).injective
    have hB_mat : op_toMatrix_equiv w₀ B = M_sing :=
      AlgEquiv.apply_symm_apply (op_toMatrix_equiv w₀) M_sing
    rw [map_smul, map_zero, hB_mat]
    apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    dsimp only [M_sing, Matrix.of_apply]
    split_ifs
    · exact canonIdem_mul_of_ne 1 (by decide : (1 : Fin 2) ≠ 0)
    · exact mul_zero _
  have hB_ne : B ≠ 0 := by
    intro h0
    have hm := congrArg (op_toMatrix_equiv w₀) h0
    have hM0 : M_sing = 0 := by
      simpa [B] using hm
    have h00 := congrFun (congrFun hM0 0) 0
    simp only [M_sing, Matrix.of_apply, ↓reduceIte, Matrix.zero_apply] at h00
    exact canonIdem_ne_zero (R := ℝ) 1 0 h00
  have hA_nnc : ¬ IsNullConeOp w₀ A := by
    rw [isNullConeOp_iff_projOpV]
    rintro ⟨k, hk⟩
    have hto : projMatrix 1 k (LinearMap.toMatrix w₀ w₀ A) = 0 := by
      rw [projMatrix_toMatrix, hk, map_zero]
    have hA_mat : LinearMap.toMatrix w₀ w₀ A = M_reg := by
      change op_toMatrix_equiv w₀ ((op_toMatrix_equiv w₀).symm M_reg) = M_reg
      exact AlgEquiv.apply_symm_apply _ _
    rw [hA_mat] at hto
    have hdet : (projMatrix 1 k M_reg).det = 0 := by rw [hto, Matrix.det_zero]
    exact hMreg_nsing ⟨k, hdet⟩
  have hA_w0 : A (w₀ 0) = (1 + u₁) • w₀ 0 := by
    have hA_mat : LinearMap.toMatrix w₀ w₀ A = M_reg :=
      AlgEquiv.apply_symm_apply (op_toMatrix_equiv w₀) M_reg
    have hsum := LinearMap.toMatrix_apply (v₁ := w₀) (v₂ := w₀) A
    have heq := w₀.sum_repr (A (w₀ 0))
    rw [← heq]
    have h0 : w₀.repr (A (w₀ 0)) 0 = 1 + u₁ := by
      have h00 := hsum 0 0
      rw [hA_mat] at h00
      simpa [M_reg] using h00.symm
    have h1 : w₀.repr (A (w₀ 0)) 1 = 0 := by
      have h10 := hsum 1 0
      rw [hA_mat] at h10
      simpa [M_reg] using h10.symm
    rw [Fin.sum_univ_two, h0, h1, zero_smul, add_zero]
  have hA_eig : IsMulticomplexEigenpair w₀ A (1 + u₁) (w₀ 0) :=
    ⟨not_inNullCone_of_mem_basis w₀ w₀ 0, hA_w0⟩
  have hA_projEig :
      projOpV w₀ 0 A (projKet w₀ 0 (w₀ 0)) = projℂ 1 0 (1 + u₁) • projKet w₀ 0 (w₀ 0) :=
    projOpV_apply_of_isMulticomplexEigenpair hA_eig 0
  exact ⟨hfin_V, hfin_W, ⟨s', hs'_basis⟩, ⟨ψ_nc, hnc_ne, hnc_in⟩,
    ⟨hMsing_det_ne, hMsing_sing, hMsing_nunit⟩,
    ⟨hMreg_nsing, hMreg_unit, hMreg_inv, hmat_proj⟩,
    ⟨hid_comm, hid_invar, hid_not_sub⟩, ⟨hB_nc, hB_ne⟩,
    ⟨hA_nnc, hA_eig, hA_projEig⟩⟩

end Witness

end Papers.arxiv_2405_04683
