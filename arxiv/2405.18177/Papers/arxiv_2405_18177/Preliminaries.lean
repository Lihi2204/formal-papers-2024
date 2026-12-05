module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A, "On the resistance
   regular graphs", arXiv:2405.18177, https://arxiv.org/abs/2405.18177. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2405_18177.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Preliminaries for Resistance-Regular Graphs: Block Inverses & Explicit Resistances

Formalizes the block `{1}`-inverse lemmas and explicit resistance-distance formulas from
Section 2 (*Preliminaries*) of Haritha T and Chithra A, "On the resistance regular graphs"
(`arXiv:2405.18177`), including the counterexample and repair for Proposition `reslexico`.

## Main declarations

- **Block `{1}`-inverses (`BlockInnerInverse`)**: `posDef_lapMatrix_submatrix`,
  `posDef_submatrix_lapMatrix`, `isUnit_submatrix_lapMatrix`,
  `isInnerInverse_lapMatrix_fromBlocks_of_const_cols`,
  `isInnerInverse_lapMatrix_reindex_of_const_cols`, `isInnerInverse_fromBlocks_schur`,
  `isInnerInverse_lapMatrix_fromBlocks_schur`.
- **Resistance formulas (`ConcreteResistances`)**: `resDist_cycleGraph`,
  `resDist_doubleGraph_same_fst_ne_snd`, `resDist_doubleGraph_ne_fst`, `resDist_doubleGraph`,
  `resDist_lexProd_top_same_fst_ne_snd`, `resDist_lexProd_top_ne_fst`, `resDist_lexProd_top`,
  `reslexico_two_branch_counterexample`.

## Source correspondence

- `resreg.tex:138-140` (`\label{L}`): `isInnerInverse_lapMatrix_fromBlocks_of_const_cols`,
  `isInnerInverse_lapMatrix_reindex_of_const_cols`.
- `resreg.tex:141-153` (`\label{pinv}`): `isInnerInverse_fromBlocks_schur`,
  `isInnerInverse_lapMatrix_fromBlocks_schur`.
- `resreg.tex:154-157` (`\label{rescycle}`): `resDist_cycleGraph`.
- `resreg.tex:164-168` (`\label{resdouble}`): `resDist_doubleGraph`.
- `resreg.tex:173-177` (`\label{reslexico}`): `resDist_lexProd_top`,
  `reslexico_two_branch_counterexample`.
-/

public section

namespace Papers.arxiv_2405_18177

open ElectricalNetwork SimpleGraph
open scoped Matrix

section BlockInnerInverse

/-- Any proper principal submatrix of the Laplacian of a connected graph is positive definite. -/
theorem posDef_lapMatrix_submatrix {V V₁ : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {f : V₁ → V}
    (hf : Function.Injective f) (hns : ∃ v₀ : V, v₀ ∉ Set.range f) :
    ((G.lapMatrix ℝ).submatrix f f).PosDef := by
  have : Finite V₁ := Finite.of_injective f hf
  have : Fintype V₁ := Fintype.ofFinite V₁
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ((G.isHermitian_lapMatrix ℝ).submatrix f)
    fun x hx ↦ ?_
  let y : V → ℝ := Function.extend f x (0 : V → ℝ)
  have hyf : ∀ i, y (f i) = x i := hf.extend_apply x (0 : V → ℝ)
  have hy0 : ∀ v, v ∉ Set.range f → y v = 0 := Function.extend_apply' x (0 : V → ℝ)
  have hsum : ∀ g : V → ℝ, (∀ v, v ∉ Set.range f → g v = 0) →
      ∑ v : V, g v = ∑ i : V₁, g (f i) := fun g hg ↦ by
    rw [← Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
    exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ hg v (by simpa using hv)).symm
  have hdot : star x ⬝ᵥ ((G.lapMatrix ℝ).submatrix f f *ᵥ x) = y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
    rw [hsum _ fun v hv ↦ by rw [hy0 v hv, zero_mul]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hyf i, hsum _ fun w hw ↦ by rw [hy0 w hw, mul_zero]]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [hyf j])
  rw [hdot, ← resistorNetwork_one_laplacianMatrix G,
    ResistorNetwork.dotProduct_laplacianMatrix_mulVec]
  refine lt_of_le_of_ne (ResistorNetwork.dirichletEnergy_nonneg _ y) fun heq ↦ ?_
  have hz := (ResistorNetwork.dirichletEnergy_eq_zero_iff_forall_reachable _ y).mp heq.symm
  obtain ⟨v₀, hv₀⟩ := hns; apply hx; ext i
  rw [← hyf i, hz (f i) v₀ ((G.resistorNetwork_supportGraph_of_pos one_pos).symm ▸
    hG.preconnected (f i) v₀), hy0 v₀ hv₀, Pi.zero_apply]

/-- The top-left principal submatrix of the reindexed Laplacian of a connected graph on
`V₁ ⊕ V₂` (with `V₂` nonempty) is positive definite. -/
theorem posDef_submatrix_lapMatrix {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Nonempty V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (e : V₁ ⊕ V₂ ≃ V)
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₁ V₂ ℝ} {L₃ : Matrix V₂ V₂ ℝ}
    (hL : (G.lapMatrix ℝ).reindex e.symm e.symm = Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃) :
    L₁.PosDef := by
  have hsub : L₁ = (G.lapMatrix ℝ).submatrix (fun i ↦ e (.inl i)) (fun i ↦ e (.inl i)) := by
    ext i j; simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using
      (congrFun (congrFun hL (.inl i)) (.inl j)).symm
  obtain ⟨v₂⟩ := ‹Nonempty V₂›
  exact hsub ▸ posDef_lapMatrix_submatrix hG (e.injective.comp Sum.inl_injective)
    ⟨e (.inr v₂), fun ⟨i, hi⟩ ↦ Sum.inl_ne_inr (e.injective hi)⟩

/-- The top-left principal submatrix `L₁` of the reindexed Laplacian of a connected graph on
`V₁ ⊕ V₂` (with `V₂` nonempty) is invertible. -/
theorem isUnit_submatrix_lapMatrix {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V] [Fintype V₁]
    [DecidableEq V₁] [Nonempty V₂] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (e : V₁ ⊕ V₂ ≃ V) {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₁ V₂ ℝ} {L₃ : Matrix V₂ V₂ ℝ}
    (hL : (G.lapMatrix ℝ).reindex e.symm e.symm = Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃) :
    IsUnit L₁ :=
  (posDef_submatrix_lapMatrix hG e hL).isUnit

private lemma fromBlocks_isSymm_of_reindex {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : V₁ ⊕ V₂ ≃ V)
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₁ V₂ ℝ} {L₃ : Matrix V₂ V₂ ℝ}
    (hL : (G.lapMatrix ℝ).reindex e.symm e.symm = Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃) :
    L₁.IsSymm ∧ L₃.IsSymm := by
  have hsym : (Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃).IsSymm := by
    rw [← hL]; ext a b
    exact (Matrix.isHermitian_iff_isSymm.mp (G.isHermitian_lapMatrix ℝ)).apply (e a) (e b)
  exact ⟨by ext i j; simpa [Matrix.fromBlocks_transpose] using
      congrFun (congrFun hsym.eq (.inl i)) (.inl j),
    by ext i j; simpa [Matrix.fromBlocks_transpose] using
      congrFun (congrFun hsym.eq (.inr i)) (.inr j)⟩

/-- **Lemma `L` (`resreg.tex:138-140`)**: block `{1}`-inverse for a reindexed connected graph
Laplacian whose off-diagonal block `L₂` has constant `-1` or `0` rows. -/
theorem isInnerInverse_lapMatrix_fromBlocks_of_const_cols {V V₁ V₂ : Type*} [Fintype V]
    [DecidableEq V] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₂] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (e : V₁ ⊕ V₂ ≃ V)
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₁ V₂ ℝ} {L₃ : Matrix V₂ V₂ ℝ}
    (hL : (G.lapMatrix ℝ).reindex e.symm e.symm = Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃)
    (hcols : ∀ i : V₁, (∀ j : V₂, L₂ i j = -1) ∨ (∀ j : V₂, L₂ i j = 0)) :
    (Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃).IsInnerInverse
      (Matrix.fromBlocks L₁⁻¹ 0 0 (L₃ - L₂ᵀ * L₁⁻¹ * L₂).hermitianPseudoInverse) := by
  classical
  have hdet := (Matrix.isUnit_iff_isUnit_det L₁).mp (isUnit_submatrix_lapMatrix hG e hL)
  have hL₁_mul := Matrix.mul_nonsing_inv L₁ hdet; have hmul_L₁ := Matrix.nonsing_inv_mul L₁ hdet
  obtain ⟨hL₁_symm, hL₃_symm⟩ := fromBlocks_isSymm_of_reindex e hL
  set K := L₂ᵀ * L₁⁻¹ * L₂; set S := L₃ - K
  have hS_herm : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by
    simp [Matrix.IsSymm, S, K, Matrix.transpose_mul, Matrix.mul_assoc,
      Matrix.transpose_nonsing_inv, hL₁_symm.eq, hL₃_symm.eq])
  have hmul_one : (Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext x; rw [← hL]; simpa [Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.sum_comp e] using
        congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) (e x)
  have hS_one : S *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    have hr1 : L₁ *ᵥ (fun _ ↦ (1 : ℝ)) + L₂ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        congrFun hmul_one (.inl i)
    have hr2 : L₂ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) + L₃ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
      ext j; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        congrFun hmul_one (.inr j)
    have hL₂_one : L₁⁻¹ *ᵥ (L₂ *ᵥ (fun _ ↦ (1 : ℝ))) = -(fun _ ↦ (1 : ℝ)) := by
      rw [eq_neg_of_add_eq_zero_right hr1, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul_L₁,
        Matrix.one_mulVec]
    rw [show S = L₃ - L₂ᵀ * L₁⁻¹ * L₂ from rfl, Matrix.sub_mulVec, eq_neg_of_add_eq_zero_right hr2,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hL₂_one, Matrix.mulVec_neg, sub_neg_eq_add,
      neg_add_cancel]
  have hS_symm : S.hermitianPseudoInverse.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_hermitianPseudoInverse S)
  have hL₂_pinv : L₂ * S.hermitianPseudoInverse = 0 := by
    have hcol : ∀ j : V₂, ∑ k : V₂, S.hermitianPseudoInverse k j = 0 := fun j ↦ by
      have h1 : S.hermitianPseudoInverse *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
        rw [← Matrix.hermitianPseudoInverse_mul_self_mul S, Matrix.mul_assoc,
          (Matrix.commute_hermitianPseudoInverse S).eq, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          hS_one, Matrix.mulVec_zero]
      simpa [Matrix.mulVec, dotProduct, hS_symm.apply] using congrFun h1 j
    ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
    rcases hcols i with hi | hi
    · simp_rw [hi, neg_one_mul, Finset.sum_neg_distrib, hcol j, neg_zero]
    · simp_rw [hi, zero_mul, Finset.sum_const_zero]
  have hpinv_L₂T : S.hermitianPseudoInverse * L₂ᵀ = 0 := by
    simpa [Matrix.transpose_mul, hS_symm.eq] using congrArg Matrix.transpose hL₂_pinv
  rw [Matrix.isInnerInverse_iff, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hL₁_mul, hL₂_pinv,
    Matrix.one_mul]
  congr 1
  · rw [Matrix.mul_assoc L₂ᵀ L₁⁻¹ L₁, hmul_L₁, Matrix.mul_one,
      Matrix.mul_assoc L₃ S.hermitianPseudoInverse L₂ᵀ, hpinv_L₂T, Matrix.mul_zero, add_zero]
  · have hA : K * S.hermitianPseudoInverse = 0 := by
      rw [show K = L₂ᵀ * L₁⁻¹ * L₂ from rfl, Matrix.mul_assoc, hL₂_pinv, Matrix.mul_zero]
    have hB : S.hermitianPseudoInverse * K = 0 := by
      rw [show K = L₂ᵀ * L₁⁻¹ * L₂ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hpinv_L₂T,
        Matrix.zero_mul, Matrix.zero_mul]
    have hL₃ : L₃ = S + K := by simp [S]
    conv_lhs => rw [hL₃]
    rw [Matrix.add_mul, hA, add_zero, Matrix.mul_add, Matrix.mul_assoc S _ K, hB,
      Matrix.mul_zero, add_zero, Matrix.mul_hermitianPseudoInverse_mul hS_herm, add_comm, ← hL₃]

/-- Reindexed vertex-type version of Lemma `L` for `G.lapMatrix ℝ`. -/
theorem isInnerInverse_lapMatrix_reindex_of_const_cols {V V₁ V₂ : Type*} [Fintype V]
    [DecidableEq V] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Nonempty V₂] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (e : V₁ ⊕ V₂ ≃ V)
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₁ V₂ ℝ} {L₃ : Matrix V₂ V₂ ℝ}
    (hL : (G.lapMatrix ℝ).reindex e.symm e.symm = Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃)
    (hcols : ∀ i : V₁, (∀ j : V₂, L₂ i j = -1) ∨ (∀ j : V₂, L₂ i j = 0)) :
    (G.lapMatrix ℝ).IsInnerInverse
      (Matrix.reindex e e
        (Matrix.fromBlocks L₁⁻¹ 0 0 (L₃ - L₂ᵀ * L₁⁻¹ * L₂).hermitianPseudoInverse)) := by
  have h := isInnerInverse_lapMatrix_fromBlocks_of_const_cols hG e hL hcols
  rw [Matrix.isInnerInverse_iff] at h ⊢
  rw [show G.lapMatrix ℝ = Matrix.reindex e e (Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃) by
    rw [← hL]; ext u v; simp [Matrix.reindex_apply, Matrix.submatrix_apply]]
  simpa only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv] using
    congrArg (Matrix.reindex e e) h

/-- **Lemma `pinv` (`resreg.tex:141-153`)**: block Schur-complement `{1}`-inverse for any real
symmetric `2 × 2` block matrix `fromBlocks L₁ L₂ L₂ᵀ L₃` with invertible `L₃`. -/
theorem isInnerInverse_fromBlocks_schur {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {L₁ : Matrix m m ℝ} {L₂ : Matrix m n ℝ} {L₃ : Matrix n n ℝ}
    (hL₁ : L₁.IsSymm) (hL₃ : L₃.IsSymm) (hu : IsUnit L₃) :
    let M : Matrix m m ℝ := L₁ - L₂ * L₃⁻¹ * L₂ᵀ
    (Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃).IsInnerInverse
      (Matrix.fromBlocks M.hermitianPseudoInverse (-M.hermitianPseudoInverse * L₂ * L₃⁻¹)
        (-L₃⁻¹ * L₂ᵀ * M.hermitianPseudoInverse)
        (L₃⁻¹ + L₃⁻¹ * L₂ᵀ * M.hermitianPseudoInverse * L₂ * L₃⁻¹)) := by
  intro M
  classical
  have hdet := (Matrix.isUnit_iff_isUnit_det L₃).mp hu
  have hL₃_mul := Matrix.mul_nonsing_inv L₃ hdet; have hmul_L₃ := Matrix.nonsing_inv_mul L₃ hdet
  have hL₃_inv_symm : (L₃⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hL₃.eq]
  have hM_herm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by
    simp [Matrix.IsSymm, M, Matrix.transpose_mul, Matrix.mul_assoc, hL₁.eq, hL₃_inv_symm.eq])
  let L := Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃
  let U : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks 1 (-L₂ * L₃⁻¹) 0 1
  let Vm : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks 1 (L₂ * L₃⁻¹) 0 1
  have hVU : Vm * U = 1 := by simp [U, Vm, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hUVT : Uᵀ * Vmᵀ = 1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hVU
  have hUT : Uᵀ = Matrix.fromBlocks 1 0 (-L₃⁻¹ * L₂ᵀ) 1 := by
    simp [U, Matrix.fromBlocks_transpose, Matrix.transpose_mul, hL₃_inv_symm.eq]
  have hcong : U * L * Uᵀ = Matrix.fromBlocks M 0 0 L₃ := by
    have h1 : U * L = Matrix.fromBlocks M 0 L₂ᵀ L₃ := by
      simp only [U, L, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, zero_add,
        Matrix.neg_mul]
      rw [← sub_eq_add_neg, ← sub_eq_add_neg, Matrix.mul_assoc L₂ L₃⁻¹ L₃, hmul_L₃,
        Matrix.mul_one, sub_self]
    rw [h1, hUT, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc L₃ L₃⁻¹ L₂ᵀ, hL₃_mul, Matrix.one_mul,
      add_neg_cancel]
  let D := Matrix.fromBlocks M.hermitianPseudoInverse 0 0 L₃⁻¹
  have hD_inner : (Matrix.fromBlocks M 0 0 L₃) * D * (Matrix.fromBlocks M 0 0 L₃) =
      Matrix.fromBlocks M 0 0 L₃ := by
    simp only [D, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.mul_hermitianPseudoInverse_mul hM_herm, Matrix.mul_assoc L₃ L₃⁻¹ L₃,
      hmul_L₃, Matrix.mul_one]
  have hG_eq : Uᵀ * D * U = Matrix.fromBlocks M.hermitianPseudoInverse
      (-M.hermitianPseudoInverse * L₂ * L₃⁻¹) (-L₃⁻¹ * L₂ᵀ * M.hermitianPseudoInverse)
      (L₃⁻¹ + L₃⁻¹ * L₂ᵀ * M.hermitianPseudoInverse * L₂ * L₃⁻¹) := by
    rw [hUT]; simp only [D, U, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg]
    congr 1 <;> simp [Matrix.mul_assoc, add_comm]
  rw [Matrix.isInnerInverse_iff, ← hG_eq]
  calc L * (Uᵀ * D * U) * L
      = (Vm * U) * (L * (Uᵀ * D * U) * L) * (Uᵀ * Vmᵀ) := by
        rw [hVU, hUVT, Matrix.one_mul, Matrix.mul_one]
    _ = Vm * ((U * L * Uᵀ) * D * (U * L * Uᵀ)) * Vmᵀ := by simp only [Matrix.mul_assoc]
    _ = (Vm * U) * L * (Uᵀ * Vmᵀ) := by
        rw [hcong, hD_inner, ← hcong]; simp only [Matrix.mul_assoc]
    _ = L := by rw [hVU, hUVT, Matrix.one_mul, Matrix.mul_one]

/-- Instantiation of Lemma `pinv` for the reindexed Laplacian of a simple graph. -/
theorem isInnerInverse_lapMatrix_fromBlocks_schur {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V]
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : V₁ ⊕ V₂ ≃ V)
    {L₁ : Matrix V₁ V₁ ℝ} {L₂ : Matrix V₁ V₂ ℝ} {L₃ : Matrix V₂ V₂ ℝ}
    (hL : (G.lapMatrix ℝ).reindex e.symm e.symm = Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃)
    (hu : IsUnit L₃) :
    let M : Matrix V₁ V₁ ℝ := L₁ - L₂ * L₃⁻¹ * L₂ᵀ
    (Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃).IsInnerInverse
      (Matrix.fromBlocks M.hermitianPseudoInverse (-M.hermitianPseudoInverse * L₂ * L₃⁻¹)
        (-L₃⁻¹ * L₂ᵀ * M.hermitianPseudoInverse)
        (L₃⁻¹ + L₃⁻¹ * L₂ᵀ * M.hermitianPseudoInverse * L₂ * L₃⁻¹)) :=
  have ⟨hL₁, hL₃⟩ := fromBlocks_isSymm_of_reindex e hL
  isInnerInverse_fromBlocks_schur hL₁ hL₃ hu

end BlockInnerInverse

section ConcreteResistances

private def cycleShiftIso (n : ℕ) [NeZero n] (i : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv := Equiv.subRight i
  map_rel_iff' {a b} := by
    rcases Nat.lt_trichotomy n 2 with hn | rfl | hn
    · have : Subsingleton (Fin n) := ⟨fun x y ↦ Fin.ext (by omega)⟩
      simp [Subsingleton.elim a b]
    · simp [SimpleGraph.cycleGraph_adj]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp [SimpleGraph.cycleGraph_adj, sub_sub_sub_cancel_right]

private lemma cycleGraph_neighborFinset_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : Fin n) :
    (cycleGraph n).neighborFinset k = {k - 1, k + 1} := by
  ext y; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h).elim
      Or.inr (fun h' ↦ Or.inl (by rw [h']; abel)), ?_⟩
  rintro (rfl | rfl)
  · exact (SimpleGraph.adj_comm (cycleGraph n) k (k - 1)).mpr
      (by simpa [sub_add_cancel] using TauCeti.cycleGraph_adj_add_one hn (k - 1))
  · exact TauCeti.cycleGraph_adj_add_one hn k

private lemma cycleGraph_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : Fin n) :
    k - 1 ≠ k + 1 := fun h ↦ by
  have hv := congrArg Fin.val (show (1 : Fin n) + 1 = 0 by rw [← sub_eq_zero.mpr h.symm]; abel)
  rw [Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n), Fin.val_zero,
    Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hv; omega

private lemma circVal_add_one_le {m : ℕ} (x : Fin (m + 3)) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 := by
  have h1 : (1 : Fin (m + 3)).val = 1 := Fin.val_one _
  have hadd : (x + 1).val ≤ x.val + 1 := by rw [Fin.val_add, h1]; exact Nat.mod_le _ _
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_add, h1]; omega
  · have hnx0 : (-x).val ≠ 0 := Fin.val_ne_of_ne (neg_ne_zero.mpr hx0)
    have hsub : (-(x + 1)).val = (-x).val - 1 := by
      rw [neg_add, ← sub_eq_add_neg,
        Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr (by omega)), h1]
    omega

private lemma circVal_le_of_walk_cycleGraph {m : ℕ} {u v : Fin (m + 3)}
    (w : (cycleGraph (m + 3)).Walk u v) : min (u - v).val (v - u).val ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hneg : ∀ y : Fin (m + 3), -(y - c) = c - y := fun y ↦ by abel
    rw [Walk.length_cons]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
    · have hle := circVal_add_one_le (-(b - c))
      rw [show -(b - c) + 1 = -(a - c) by
        rw [show a - c = (b - c) - 1 by rw [h]; abel]; abel] at hle
      rw [min_comm (-(a - c)).val _, neg_neg, neg_neg, hneg a, hneg b] at hle; omega
    · have hle := circVal_add_one_le (b - c)
      rw [← show a - c = (b - c) + 1 by rw [h]; abel, hneg a, hneg b] at hle; omega

private lemma exists_walk_cycleGraph_of_sub {m : ℕ} :
    ∀ (d : ℕ) (x y : Fin (m + 3)), (y - x).val = d →
      ∃ w : (cycleGraph (m + 3)).Walk x y, w.length = d
  | 0, x, y, h => by
    obtain rfl : x = y := (sub_eq_zero.mp (Fin.ext (by simp [h]))).symm; exact ⟨.nil, rfl⟩
  | d + 1, x, y, h => by
    have hv1 : (1 : Fin (m + 3)).val = 1 := Fin.val_one _
    have h1 : (1 : Fin (m + 3)) ≤ y - x := by rw [Fin.le_iff_val_le_val, hv1]; omega
    have hd' : (y - (x + 1)).val = d := by
      rw [show y - (x + 1) = (y - x) - 1 by abel, Fin.sub_val_of_le h1, hv1]; omega
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_of_sub d (x + 1) y hd'
    exact ⟨.cons (TauCeti.cycleGraph_adj_add_one (by omega) x) w', by simp [hw']⟩

private lemma dist_cycleGraph_eq {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).dist i j = min (j - i).val (i - j).val := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; rw [SimpleGraph.dist]
  have hed : (cycleGraph (m + 3)).edist i j = ((min (j - i).val (i - j).val : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ (SimpleGraph.edist_eq_sInf.symm ▸ le_sInf
      (Set.forall_mem_range.mpr fun w ↦ Nat.cast_le.mpr
        ((min_comm (j - i).val (i - j).val).symm ▸ circVal_le_of_walk_cycleGraph w)))
    obtain ⟨w₁, hw₁⟩ := exists_walk_cycleGraph_of_sub (j - i).val i j rfl
    obtain ⟨w₂, hw₂⟩ := exists_walk_cycleGraph_of_sub (i - j).val j i rfl
    rcases le_total (j - i).val (i - j).val with hle | hle
    · rw [min_eq_left hle]; exact hw₁ ▸ SimpleGraph.edist_le w₁
    · rw [min_eq_right hle, SimpleGraph.edist_comm]; exact hw₂ ▸ SimpleGraph.edist_le w₂
  rw [hed, ENat.toNat_natCast]

private lemma min_sub_val_le_half {n : ℕ} [NeZero n] (i j : Fin n) :
    min (j - i).val (i - j).val ≤ n / 2 := by
  rcases eq_or_ne i j with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt <;>
      [have h1 := Fin.coe_sub_iff_le.mpr hlt.le; have h1 := Fin.coe_sub_iff_le.mpr hgt.le] <;>
      [have h2 := Fin.coe_sub_iff_lt.mpr hlt; have h2 := Fin.coe_sub_iff_lt.mpr hgt] <;> omega

/-- **Lemma `rescycle` (`resreg.tex:154-157`)**: exact resistance distance on the cycle graph
`cycleGraph n` for `n ≥ 3`. -/
theorem resDist_cycleGraph {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    resDist (cycleGraph n) i j =
      ((n : ℝ) - ((cycleGraph n).dist i j : ℝ)) * ((cycleGraph n).dist i j : ℝ) / (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩; rw [dist_cycleGraph_eq hn i j]
  have hd_le := min_sub_val_le_half i j
  suffices hzero : ∀ d : ℕ, d ≤ n / 2 → ∀ (hd : d < n),
      resDist (cycleGraph n) 0 ⟨d, hd⟩ = ((n : ℝ) - (d : ℝ)) * (d : ℝ) / (n : ℝ) by
    have hshift : ∀ a b : Fin n, (b - a).val ≤ n / 2 →
        resDist (cycleGraph n) a b = ((n : ℝ) - (b - a).val) * (b - a).val / n := fun a b h ↦ by
      have h1 := resDist_map_iso (cycleShiftIso n a) a b
      rw [show cycleShiftIso n a a = 0 from sub_self a] at h1
      exact h1.symm.trans (hzero _ h (b - a).isLt)
    rcases min_cases (j - i).val (i - j).val with ⟨hm, _⟩ | ⟨hm, _⟩
    · simpa [hm] using hshift i j (hm ▸ hd_le)
    · rw [resDist_symm]; simpa [hm] using hshift j i (hm ▸ hd_le)
  intro d hd_half _; rcases Nat.eq_zero_or_pos d with rfl | hd_pos; · simp
  have hd_lt : d < n - 1 := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let φ : Fin n → ℝ := fun k ↦ if k.val ≤ d
    then ((d : ℝ) - k.val) * ((n : ℝ) - d) / n else ((k.val : ℝ) - d) * d / n
  have hφ_le : ∀ {x : Fin n}, x.val ≤ d →
      φ x = ((d : ℝ) - x.val) * ((n : ℝ) - d) / n := fun hx ↦ by simp [φ, hx]
  have hφ_ge : ∀ {x : Fin n}, d ≤ x.val → φ x = ((x.val : ℝ) - d) * d / n := fun {x} hx ↦ by
    by_cases h : x.val ≤ d
    · have : (x.val : ℝ) = d := by exact_mod_cast le_antisymm h hx
      simp [φ, h, this]
    · simp [φ, h]
  have h1_val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hdiff : ∀ x : Fin n, φ x - φ (x + 1) =
      if x.val < d then ((n : ℝ) - d) / n else -(d : ℝ) / n := fun x ↦ by
    by_cases hx : x.val < d
    · have hs : (x + 1).val = x.val + 1 := by rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
      simp only [hx, ↓reduceIte, hφ_le hx.le, hφ_le (by rw [hs]; omega), hs, Nat.cast_add,
        Nat.cast_one]; field_simp [hn_ne]; ring
    · simp only [hx, ↓reduceIte, hφ_ge (by omega : d ≤ x.val)]
      by_cases hxn : x.val + 1 = n
      · have hs0 : (x + 1).val = 0 := by rw [Fin.val_add, h1_val, hxn, Nat.mod_self]
        have hxr : (x.val : ℝ) = n - 1 := by
          have := congrArg (Nat.cast (R := ℝ)) hxn; push_cast at this; linarith
        rw [hφ_le (by rw [hs0]; omega), hs0, Nat.cast_zero, hxr]; field_simp [hn_ne]; ring
      · have hs : (x + 1).val = x.val + 1 := by
          rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
        rw [hφ_ge (by rw [hs]; omega), hs, Nat.cast_add, Nat.cast_one]
        field_simp [hn_ne]; ring
  have hpot : ((cycleGraph n).resistorNetwork 1).IsUnitPotential 0 ⟨d, by omega⟩ φ := by
    rw [ResistorNetwork.isUnitPotential_def]; intro k; rw [ResistorNetwork.netCurrent_apply]
    have hcond : ∀ y : Fin n, ((cycleGraph n).resistorNetwork 1).conductance k y =
        if y ∈ ({k - 1, k + 1} : Finset (Fin n)) then 1 else 0 := fun y ↦ by
      rw [← cycleGraph_neighborFinset_eq hn k]
      by_cases hy : (cycleGraph n).Adj k y <;> simp [SimpleGraph.mem_neighborFinset, hy]
    simp_rw [hcond, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_pair (cycleGraph_sub_one_ne_add_one hn k)]
    rw [show (φ k - φ (k - 1)) + (φ k - φ (k + 1)) =
        (φ k - φ (k + 1)) - (φ (k - 1) - φ ((k - 1) + 1)) by rw [sub_add_cancel]; ring,
      hdiff k, hdiff (k - 1)]
    have hne0 : (⟨d, by omega⟩ : Fin n) ≠ 0 := fun h ↦ hd_pos.ne' (congrArg Fin.val h)
    by_cases hk0 : k = 0
    · subst hk0; rw [unitDemand_apply_left hne0.symm]
      have hp : ((0 : Fin n) - 1).val = n - 1 := by
        rw [zero_sub, Fin.val_neg, h1_val]; simp [show n ≠ 1 by omega]
      simp only [show (0 : Fin n).val < d from hd_pos,
        show ¬ ((0 : Fin n) - 1).val < d by rw [hp]; omega, ↓reduceIte]
      field_simp [hn_ne]; ring
    · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      have hp : (k - 1).val = k.val - 1 := by
        rw [Fin.coe_sub_iff_le.mpr (Fin.le_iff_val_le_val.mpr (by omega)), h1_val]
      by_cases hkd : k.val = d
      · have hk : k = ⟨d, by omega⟩ := Fin.ext hkd
        rw [hk, unitDemand_apply_right hne0.symm]
        simp only [show ¬ (⟨d, by omega⟩ : Fin n).val < d by dsimp; omega,
          show ((⟨d, by omega⟩ : Fin n) - 1).val < d by rw [← hk, hp]; omega, ↓reduceIte]
        field_simp [hn_ne]; ring
      · rw [unitDemand_apply_of_ne hk0 fun h ↦ hkd (congrArg Fin.val h)]
        have hiff : (k - 1).val < d ↔ k.val < d := by rw [hp]; omega
        by_cases hlt : k.val < d <;> simp [hlt, hiff]
  rw [resDist_eq_of_isUnitPotential hpot, hφ_le (Nat.zero_le d), hφ_le le_rfl]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, sub_self, zero_mul, zero_div]; ring

private lemma degree_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (u : V) : 0 < G.degree u := by
  obtain ⟨v, huv⟩ := exists_ne u; obtain ⟨w⟩ := hG.preconnected u v
  rcases w with _ | ⟨hadj, _⟩
  · exact (huv rfl).elim
  · rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset u _).mpr hadj⟩

private lemma netCurrent_twoCopy {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : SimpleGraph (V × Bool)) (adjSame : Bool)
    (hadj : ∀ w b y, H.Adj (w, b) y ↔ G.Adj w y.1 ∨ (adjSame = true ∧ w = y.1 ∧ y.2 = !b))
    (φ : V × Bool → ℝ) (w : V) (b : Bool) :
    ((H.resistorNetwork 1).netCurrent φ (w, b)) =
      (if adjSame then (1 : ℝ) else 0) * (φ (w, b) - φ (w, !b)) +
        ∑ z ∈ G.neighborFinset w, (2 * φ (w, b) - (φ (z, true) + φ (z, false))) := by
  classical
  rw [ResistorNetwork.netCurrent_apply]
  have hcond : ∀ y : V × Bool, (H.resistorNetwork 1).conductance (w, b) y =
      if G.Adj w y.1 ∨ (adjSame = true ∧ w = y.1 ∧ y.2 = !b) then 1 else 0 := fun y ↦ by
    by_cases h : G.Adj w y.1 ∨ (adjSame = true ∧ w = y.1 ∧ y.2 = !b)
    · simp [SimpleGraph.resistorNetwork_conductance_of_adj one_pos ((hadj w b y).mpr h), h]
    · simp [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 (mt (hadj w b y).mp h), h]
  simp_rw [hcond, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have hprod : ∑ y ∈ G.neighborFinset w ×ˢ (Finset.univ : Finset Bool), (φ (w, b) - φ y) =
      ∑ z ∈ G.neighborFinset w, (2 * φ (w, b) - (φ (z, true) + φ (z, false))) := by
    rw [Finset.sum_product]; exact Finset.sum_congr rfl fun z _ ↦ by rw [Fintype.sum_bool]; ring
  cases adjSame
  · simp only [Bool.false_eq_true, false_and, or_false, ↓reduceIte, zero_add]
    rwa [show Finset.univ.filter (fun y : V × Bool ↦ G.Adj w y.1) =
        G.neighborFinset w ×ˢ (Finset.univ : Finset Bool) by
      ext y; simp [SimpleGraph.mem_neighborFinset]]
  · simp only [true_and, ↓reduceIte]
    have hfilt : Finset.univ.filter (fun y : V × Bool ↦ G.Adj w y.1 ∨ (w = y.1 ∧ y.2 = !b)) =
        insert (w, !b) (G.neighborFinset w ×ˢ (Finset.univ : Finset Bool)) := by
      ext ⟨z, c⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_product, SimpleGraph.mem_neighborFinset, and_true, Prod.mk.injEq]; tauto
    rw [hfilt, Finset.sum_insert (by simp [SimpleGraph.mem_neighborFinset]), hprod]

private lemma netCurrent_doubleGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : V × Bool → ℝ) (w : V) (b : Bool) :
    ((doubleGraph G).resistorNetwork 1).netCurrent φ (w, b) =
      (0 : ℝ) * (φ (w, b) - φ (w, !b)) +
        ∑ z ∈ G.neighborFinset w, (2 * φ (w, b) - (φ (z, true) + φ (z, false))) := by
  simpa using netCurrent_twoCopy (doubleGraph G) false (fun w b y ↦ by simp [doubleGraph_adj])
    φ w b

private lemma netCurrent_lexProd_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : V × Bool → ℝ) (w : V) (b : Bool) :
    ((G.lexProd (⊤ : SimpleGraph Bool)).resistorNetwork 1).netCurrent φ (w, b) =
      (1 : ℝ) * (φ (w, b) - φ (w, !b)) +
        ∑ z ∈ G.neighborFinset w, (2 * φ (w, b) - (φ (z, true) + φ (z, false))) := by
  simpa using netCurrent_twoCopy (G.lexProd (⊤ : SimpleGraph Bool)) true
    (fun w b y ↦ by
      rw [SimpleGraph.lexProd_adj, SimpleGraph.top_adj]; cases b <;> cases y.2 <;> simp)
    φ w b

private lemma resDist_twoCopy_same_fst_ne_snd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph (V × Bool)} (α : ℝ)
    (hnet : ∀ (φ : V × Bool → ℝ) (w : V) (b : Bool),
      ((H.resistorNetwork 1).netCurrent φ (w, b)) = α * (φ (w, b) - φ (w, !b)) +
        ∑ z ∈ G.neighborFinset w, (2 * φ (w, b) - (φ (z, true) + φ (z, false))))
    (u : V) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) (hd_ne : (G.degree u : ℝ) + α ≠ 0) :
    resDist H (u, b₁) (u, b₂) = ((G.degree u : ℝ) + α)⁻¹ := by
  classical
  let d := (G.degree u : ℝ) + α
  let φ : V × Bool → ℝ := fun p ↦ if p.1 = u then (if p.2 = b₁ then d⁻¹ else 0) else (2 * d)⁻¹
  have hpot : (H.resistorNetwork 1).IsUnitPotential (u, b₁) (u, b₂) φ := by
    rw [ResistorNetwork.isUnitPotential_def]; rintro ⟨w, b⟩; rw [hnet]
    by_cases hwu : w = u
    · subst hwu
      have hconst : ∀ z ∈ G.neighborFinset w,
          2 * φ (w, b) - (φ (z, true) + φ (z, false)) = 2 * φ (w, b) - d⁻¹ := fun z hz ↦ by
        simp [φ, ((G.mem_neighborFinset w z).mp hz).ne']; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, G.card_neighborFinset_eq_degree,
        nsmul_eq_mul]
      have hne_pair : (w, b₁) ≠ (w, b₂) := fun h ↦ hb (congrArg Prod.snd h)
      by_cases hbb : b = b₁
      · subst hbb; rw [unitDemand_apply_left hne_pair]
        simp only [φ, ↓reduceIte, Bool.not_ne_self, sub_zero]
        rw [show α * d⁻¹ + (G.degree w : ℝ) * (2 * d⁻¹ - d⁻¹) = d * d⁻¹ by dsimp [d]; ring,
          mul_inv_cancel₀ hd_ne]
      · have hb2 : b = b₂ := by cases b <;> cases b₁ <;> cases b₂ <;> simp_all
        subst hb2; rw [unitDemand_apply_right hne_pair]
        have hnb : (!b) = b₁ := by cases b <;> cases b₁ <;> simp_all
        simp only [φ, ↓reduceIte, hbb, hnb]
        rw [show α * (0 - d⁻¹) + (G.degree w : ℝ) * (2 * 0 - d⁻¹) = -(d * d⁻¹) by
            dsimp [d]; ring,
          mul_inv_cancel₀ hd_ne]
    · rw [unitDemand_apply_of_ne (fun h ↦ hwu (congrArg Prod.fst h))
          (fun h ↦ hwu (congrArg Prod.fst h)),
        show φ (w, b) - φ (w, !b) = 0 by simp [φ, hwu], mul_zero, zero_add]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzu : z = u
      · subst hzu; cases b₁ <;> simp [φ, hwu] <;> ring
      · simp [φ, hwu, hzu]; ring
  rw [resDist_eq_of_isUnitPotential hpot]; simp [φ, hb.symm, d]

private lemma resDist_twoCopy_ne_fst {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {H : SimpleGraph (V × Bool)} (α : ℝ)
    (hnet : ∀ (φ : V × Bool → ℝ) (w : V) (b : Bool),
      ((H.resistorNetwork 1).netCurrent φ (w, b)) = α * (φ (w, b) - φ (w, !b)) +
        ∑ z ∈ G.neighborFinset w, (2 * φ (w, b) - (φ (z, true) + φ (z, false))))
    {x y : V × Bool} (hxy : x.1 ≠ y.1)
    (hd₁_ne : (G.degree x.1 : ℝ) + α ≠ 0) (hd₂_ne : (G.degree y.1 : ℝ) + α ≠ 0) :
    resDist H x y = resDist G x.1 y.1 / 4 + (4 * ((G.degree x.1 : ℝ) + α))⁻¹ +
      (4 * ((G.degree y.1 : ℝ) + α))⁻¹ := by
  classical
  rcases x with ⟨u₁, b₁⟩; rcases y with ⟨u₂, b₂⟩; dsimp only at hxy hd₁_ne hd₂_ne
  obtain ⟨ψ, hψ⟩ := ((G.resistorNetwork 1).exists_isUnitPotential_iff_reachable u₁ u₂).mpr
    ((G.resistorNetwork_supportGraph_of_pos one_pos).symm ▸ hG.preconnected u₁ u₂)
  have hψ_net : ∀ w : V, ∑ z ∈ G.neighborFinset w, (ψ w - ψ z) = unitDemand u₁ u₂ w := fun w ↦ by
    have h := (ResistorNetwork.isUnitPotential_def _ _ _ _).mp hψ w
    rw [ResistorNetwork.netCurrent_apply] at h
    have hcond : ∀ z : V, ((G.resistorNetwork 1).conductance w z) * (ψ w - ψ z) =
        if z ∈ G.neighborFinset w then ψ w - ψ z else 0 := fun z ↦ by
      by_cases hadj : G.Adj w z <;> simp [SimpleGraph.mem_neighborFinset, hadj]
    simp_rw [hcond, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at h
    exact h
  let α₁ := (4 * ((G.degree u₁ : ℝ) + α))⁻¹; let α₂ := -(4 * ((G.degree u₂ : ℝ) + α))⁻¹
  let c : V → Bool → ℝ := fun w b ↦ if w = u₁ then (if b = b₁ then α₁ else -α₁)
    else if w = u₂ then (if b = b₂ then α₂ else -α₂) else 0
  let φ : V × Bool → ℝ := fun p ↦ ψ p.1 / 4 + c p.1 p.2
  have hc_neg : ∀ w b, c w (!b) = -c w b := fun w b ↦ by
    by_cases h1 : w = u₁
    · subst h1; cases b <;> cases b₁ <;> simp [c]
    · by_cases h2 : w = u₂
      · subst h2; cases b <;> cases b₂ <;> simp [c, hxy.symm]
      · simp [c, h1, h2]
  have hsum_z : ∀ z : V, φ (z, true) + φ (z, false) = ψ z / 2 := fun z ↦ by
    dsimp only [φ]; rw [show false = !true from rfl, hc_neg]; ring
  have hpot : (H.resistorNetwork 1).IsUnitPotential (u₁, b₁) (u₂, b₂) φ := by
    rw [ResistorNetwork.isUnitPotential_def]; rintro ⟨w, b⟩; rw [hnet]; simp_rw [hsum_z]
    have hsplit : ∀ d : ℝ, ∑ z ∈ G.neighborFinset w, (2 * (ψ w / 4 + d) - ψ z / 2) =
        (1 / 2 : ℝ) * (∑ z ∈ G.neighborFinset w, (ψ w - ψ z)) + 2 * (G.degree w : ℝ) * d :=
      fun d ↦ by
        simp_rw [show ∀ z : V, 2 * (ψ w / 4 + d) - ψ z / 2 = (1 / 2 : ℝ) * (ψ w - ψ z) + 2 * d
          from fun z ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          G.card_neighborFinset_eq_degree, nsmul_eq_mul]; ring
    dsimp only [φ]; rw [hc_neg w b, hsplit (c w b), hψ_net w]
    rw [show α * (ψ w / 4 + c w b - (ψ w / 4 + -c w b)) +
        ((1 / 2 : ℝ) * unitDemand u₁ u₂ w + 2 * (G.degree w : ℝ) * c w b) =
        (1 / 2 : ℝ) * unitDemand u₁ u₂ w + 2 * ((G.degree w : ℝ) + α) * c w b by ring,
      unitDemand_eq_single_sub_single, unitDemand_eq_single_sub_single]
    simp only [Pi.sub_apply, Pi.single_apply, Prod.mk.injEq, c]
    by_cases hw1 : w = u₁
    · subst hw1; simp only [↓reduceIte, true_and, hxy, false_and]
      by_cases hbb : b = b₁ <;> simp only [hbb, ↓reduceIte, α₁] <;>
        · field_simp [hd₁_ne]; ring
    · by_cases hw2 : w = u₂
      · subst hw2; simp only [hw1, ↓reduceIte, true_and, false_and]
        by_cases hbb : b = b₂ <;> simp only [hbb, ↓reduceIte, α₂] <;>
          · field_simp [hd₂_ne]; ring
      · simp [hw1, hw2]
  rw [resDist_eq_of_isUnitPotential hpot, resDist_eq_of_isUnitPotential hψ]
  simp only [φ, c, ↓reduceIte, hxy.symm, α₁, α₂]; ring

private lemma resDist_twoCopy_ite {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph (V × Bool)} (f : V → ℝ) (g : V → V → ℝ)
    (hsame : ∀ (u : V) {b₁ b₂ : Bool}, b₁ ≠ b₂ → resDist H (u, b₁) (u, b₂) = f u)
    (hne : ∀ {x y : V × Bool}, x.1 ≠ y.1 → resDist H x y = g x.1 y.1) (x y : V × Bool) :
    resDist H x y = if x = y then 0 else if x.1 = y.1 then f x.1 else g x.1 y.1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hfst : x.1 = y.1
    · rcases x with ⟨u, b₁⟩; rcases y with ⟨v, b₂⟩; dsimp only at hfst; subst hfst
      simp only [hxy, ↓reduceIte]; exact hsame u fun h ↦ hxy (Prod.ext rfl h)
    · simp only [hxy, hfst, ↓reduceIte]; exact hne hfst

/-- **Theorem `resdouble` (same-fiber branch, `resreg.tex:166`)**: for a connected graph `G`
on `≥ 2` vertices, `r((u, b₁), (u, b₂)) = deg_G(u)⁻¹` for `b₁ ≠ b₂`. -/
theorem resDist_doubleGraph_same_fst_ne_snd {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (u : V) {b₁ b₂ : Bool}
    (hb : b₁ ≠ b₂) :
    resDist (doubleGraph G) (u, b₁) (u, b₂) = (G.degree u : ℝ)⁻¹ := by
  have hd : (G.degree u : ℝ) + 0 ≠ 0 := by
    rw [add_zero]; exact (Nat.cast_pos.mpr (degree_pos_of_connected hG u)).ne'
  simpa using resDist_twoCopy_same_fst_ne_snd 0 (netCurrent_doubleGraph (G := G)) u hb hd

/-- **Theorem `resdouble` (distinct-base branch, `resreg.tex:167`)**: for a connected graph `G`,
if `x.1 ≠ y.1` then `r(x, y) = (r_G(x.1, y.1) + deg_G(x.1)⁻¹ + deg_G(y.1)⁻¹) / 4`. -/
theorem resDist_doubleGraph_ne_fst {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {x y : V × Bool} (hxy : x.1 ≠ y.1) :
    resDist (doubleGraph G) x y =
      (resDist G x.1 y.1 + (G.degree x.1 : ℝ)⁻¹ + (G.degree y.1 : ℝ)⁻¹) / 4 := by
  have : Nontrivial V := ⟨⟨x.1, y.1, hxy⟩⟩
  have hd₁ : (G.degree x.1 : ℝ) + 0 ≠ 0 := by
    rw [add_zero]; exact (Nat.cast_pos.mpr (degree_pos_of_connected hG x.1)).ne'
  have hd₂ : (G.degree y.1 : ℝ) + 0 ≠ 0 := by
    rw [add_zero]; exact (Nat.cast_pos.mpr (degree_pos_of_connected hG y.1)).ne'
  rw [resDist_twoCopy_ne_fst hG 0 (netCurrent_doubleGraph (G := G)) hxy hd₁ hd₂]
  simp only [add_zero]; ring

/-- **Theorem `resdouble` (`resreg.tex:164-168`)**: complete 3-branch resistance distance formula
on the double graph `doubleGraph G` of a connected graph `G` on `≥ 2` vertices. -/
theorem resDist_doubleGraph {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (x y : V × Bool) :
    resDist (doubleGraph G) x y =
      if x = y then 0
      else if x.1 = y.1 then (G.degree x.1 : ℝ)⁻¹
      else (resDist G x.1 y.1 + (G.degree x.1 : ℝ)⁻¹ + (G.degree y.1 : ℝ)⁻¹) / 4 :=
  resDist_twoCopy_ite (fun u ↦ (G.degree u : ℝ)⁻¹)
    (fun u v ↦ (resDist G u v + (G.degree u : ℝ)⁻¹ + (G.degree v : ℝ)⁻¹) / 4)
    (resDist_doubleGraph_same_fst_ne_snd hG) (fun {_ _} h ↦ resDist_doubleGraph_ne_fst hG h) x y

/-- **Proposition `reslexico` (same-fiber branch, `resreg.tex:175`)**: for any graph `G` and
vertex `u`, `r_{G[K₂]}((u, b₁), (u, b₂)) = (deg_G(u) + 1)⁻¹` for `b₁ ≠ b₂`. -/
theorem resDist_lexProd_top_same_fst_ne_snd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u : V) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    resDist (G.lexProd (⊤ : SimpleGraph Bool)) (u, b₁) (u, b₂) = ((G.degree u : ℝ) + 1)⁻¹ :=
  resDist_twoCopy_same_fst_ne_snd 1 (netCurrent_lexProd_top (G := G)) u hb (by positivity)

/-- **Proposition `reslexico` (distinct-base branch, `resreg.tex:176`)**: for `G` connected,
if `x.1 ≠ y.1` then
`r_{G[K₂]}(x, y) = r_G(x.1, y.1) / 4 + (4 * deg(x.1) + 4)⁻¹ + (4 * deg(y.1) + 4)⁻¹`. -/
theorem resDist_lexProd_top_ne_fst {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {x y : V × Bool} (hxy : x.1 ≠ y.1) :
    resDist (G.lexProd (⊤ : SimpleGraph Bool)) x y =
      resDist G x.1 y.1 / 4 + (4 * (G.degree x.1 : ℝ) + 4)⁻¹ +
        (4 * (G.degree y.1 : ℝ) + 4)⁻¹ := by
  rw [resDist_twoCopy_ne_fst hG 1 (netCurrent_lexProd_top (G := G)) hxy
    (by positivity) (by positivity)]
  ring_nf

/-- **Proposition `reslexico` (repaired 3-branch formula, `resreg.tex:173-177`)**: exact
resistance distance on the lexicographic product `G.lexProd (⊤ : SimpleGraph Bool)`. -/
theorem resDist_lexProd_top {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (x y : V × Bool) :
    resDist (G.lexProd (⊤ : SimpleGraph Bool)) x y =
      if x = y then 0
      else if x.1 = y.1 then ((G.degree x.1 : ℝ) + 1)⁻¹
      else resDist G x.1 y.1 / 4 + (4 * (G.degree x.1 : ℝ) + 4)⁻¹ +
        (4 * (G.degree y.1 : ℝ) + 4)⁻¹ :=
  resDist_twoCopy_ite (fun u ↦ ((G.degree u : ℝ) + 1)⁻¹)
    (fun u v ↦ resDist G u v / 4 + (4 * (G.degree u : ℝ) + 4)⁻¹ + (4 * (G.degree v : ℝ) + 4)⁻¹)
    resDist_lexProd_top_same_fst_ne_snd (fun {_ _} h ↦ resDist_lexProd_top_ne_fst hG h) x y

/-- **Counterexample to the literal 2-branch statement of Proposition `reslexico`
(`resreg.tex:175-176`)**: on `K₂ = ⊤ : SimpleGraph (Fin 2)` at `x = y = (0, false)`, the
literal "otherwise" branch evaluates to `(4 : ℝ)⁻¹ ≠ 0 = resDist (K₂.lexProd ⊤) x x`. -/
theorem reslexico_two_branch_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let x : Fin 2 × Bool := (0, false)
    let twoBranch : ℝ :=
      if x.1 = x.1 ∧ x.2 ≠ x.2 then ((G.degree x.1 : ℝ) + 1)⁻¹
      else resDist G x.1 x.1 / 4 + (4 * (G.degree x.1 : ℝ) + 4)⁻¹ +
        (4 * (G.degree x.1 : ℝ) + 4)⁻¹
    twoBranch = (4 : ℝ)⁻¹ ∧ twoBranch ≠ resDist (G.lexProd (⊤ : SimpleGraph Bool)) x x := by
  dsimp only; have hdeg : ((⊤ : SimpleGraph (Fin 2)).degree (0 : Fin 2) : ℝ) = 1 := by simp
  have hval : (if (0 : Fin 2) = 0 ∧ false ≠ false
      then (((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ) + 1)⁻¹
      else resDist (⊤ : SimpleGraph (Fin 2)) 0 0 / 4 +
        (4 * ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ) + 4)⁻¹ +
        (4 * ((⊤ : SimpleGraph (Fin 2)).degree 0 : ℝ) + 4)⁻¹) = (4 : ℝ)⁻¹ := by
    simp only [resDist_self, zero_div, zero_add, hdeg, ne_eq, not_true_eq_false, and_false,
      ↓reduceIte]; norm_num
  exact ⟨hval, by rw [hval, resDist_self]; norm_num⟩

end ConcreteResistances

end Papers.arxiv_2405_18177
