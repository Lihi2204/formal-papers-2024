module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Paupa, Piotr M. Sołtan,
   "Invariants of the quantum graph of the partial trace", arXiv:2408.16858 (v1),
   https://arxiv.org/abs/2408.16858v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2408_16858.OperatorSystemGraph
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Partial Trace Channels and the Operator System $B(\mathbb{C}^n) \otimes \mathds{1}_k$

This module formalizes the finite-dimensional Hilbert spaces $\mathbb{C}^n$, $\mathbb{C}^k$,
the Kraus representation of the partial trace quantum channel $\mathrm{Tr}_n \otimes \mathrm{id}_k$,
the complementary partial trace $\mathrm{id}_n \otimes \mathrm{Tr}_k$, the associated operator
system $S = B(\mathbb{C}^n) \otimes \mathds{1}_k$, and the characterization Eq. (2.1) of its
Hilbert–Schmidt orthogonal complement $S^\perp$ from Section 2 of Wojciech Paupa and Piotr M.
Sołtan, *Invariants of the quantum graph of the partial trace* (`arXiv:2408.16858v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_16858.Cn`, `Papers.arxiv_2408_16858.Ck`,
  `Papers.arxiv_2408_16858.stdCn`, `Papers.arxiv_2408_16858.stdCk`,
  `Papers.arxiv_2408_16858.tensorBasis`
- `Papers.arxiv_2408_16858.krausProj`, `Papers.arxiv_2408_16858.krausProjRight`
- `Papers.arxiv_2408_16858.partialTraceLeft`, `Papers.arxiv_2408_16858.partialTraceLeftLM`,
  `Papers.arxiv_2408_16858.partialTraceRight`, `Papers.arxiv_2408_16858.partialTraceRightLM`
- `Papers.arxiv_2408_16858.opTrace_mapL_one_mul`,
  `Papers.arxiv_2408_16858.partialTraceLeft_nonneg`,
  `Papers.arxiv_2408_16858.partialTraceRight_nonneg`
- `Papers.arxiv_2408_16858.cstarMatrixEquivOfBasis`,
  `Papers.arxiv_2408_16858.cstarMatrix_partialTraceLeft`,
  `Papers.arxiv_2408_16858.cstarMatrix_partialTraceRight`
- `Papers.arxiv_2408_16858.partialTraceSystem`,
  `Papers.arxiv_2408_16858.mem_partialTraceSystem_iff`,
  `Papers.arxiv_2408_16858.mem_hsOrthogonal_partialTraceSystem_iff`

## Source correspondence

- `main.tex`, lines 157–181 (Section 2 setup and
  Eq. `\eqref{eq:Sperp}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16858

open scoped InnerProductSpace TensorProduct

/-! ### Standard spaces $\mathbb{C}^n$, $\mathbb{C}^k$ and orthonormal bases -/

section StandardSpaces

/-- The standard $n$-dimensional complex Hilbert space $\mathbb{C}^n$. -/
abbrev Cn (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The standard $k$-dimensional complex Hilbert space $\mathbb{C}^k$. -/
abbrev Ck (k : ℕ) := EuclideanSpace ℂ (Fin k)

/-- The canonical orthonormal basis $\{e_1^n, \dots, e_n^n\}$ of $\mathbb{C}^n$. -/
noncomputable def stdCn (n : ℕ) : OrthonormalBasis (Fin n) ℂ (Cn n) :=
  EuclideanSpace.basisFun (Fin n) ℂ

/-- Unfolding identity for `stdCn`. -/
theorem stdCn_def (n : ℕ) : stdCn n = EuclideanSpace.basisFun (Fin n) ℂ := by rfl

theorem stdCn_eq_single (n : ℕ) (i : Fin n) :
    stdCn n i = EuclideanSpace.single i (1 : ℂ) := by
  rw [stdCn_def, EuclideanSpace.basisFun_apply]

theorem inner_stdCn_left (n : ℕ) (i : Fin n) (x : Cn n) : ⟪stdCn n i, x⟫_ℂ = x i := by
  rw [stdCn_def, EuclideanSpace.basisFun_inner]

theorem stdCn_repr (n : ℕ) (x : Cn n) (i : Fin n) : (stdCn n).repr x i = x i := by
  rw [stdCn_def, EuclideanSpace.basisFun_repr]

/-- The canonical orthonormal basis $\{e_1^k, \dots, e_k^k\}$ of $\mathbb{C}^k$. -/
noncomputable def stdCk (k : ℕ) : OrthonormalBasis (Fin k) ℂ (Ck k) :=
  EuclideanSpace.basisFun (Fin k) ℂ

/-- Unfolding identity for `stdCk`. -/
theorem stdCk_def (k : ℕ) : stdCk k = EuclideanSpace.basisFun (Fin k) ℂ := by rfl

theorem stdCk_eq_single (k : ℕ) (j : Fin k) :
    stdCk k j = EuclideanSpace.single j (1 : ℂ) := by
  rw [stdCk_def, EuclideanSpace.basisFun_apply]

theorem inner_stdCk_left (k : ℕ) (j : Fin k) (y : Ck k) : ⟪stdCk k j, y⟫_ℂ = y j := by
  rw [stdCk_def, EuclideanSpace.basisFun_inner]

theorem stdCk_repr (k : ℕ) (y : Ck k) (j : Fin k) : (stdCk k).repr y j = y j := by
  rw [stdCk_def, EuclideanSpace.basisFun_repr]

/-- The product orthonormal basis $\{e_i^n \otimes e_j^k\}$ of
$\mathbb{C}^n \otimes \mathbb{C}^k$. -/
noncomputable def tensorBasis (n k : ℕ) :
    OrthonormalBasis (Fin n × Fin k) ℂ (Cn n ⊗[ℂ] Ck k) :=
  (stdCn n).tensorProduct (stdCk k)

/-- Unfolding identity for `tensorBasis`. -/
theorem tensorBasis_def (n k : ℕ) :
    tensorBasis n k = (stdCn n).tensorProduct (stdCk k) := by rfl

@[simp]
theorem tensorBasis_apply (n k : ℕ) (i : Fin n) (j : Fin k) :
    tensorBasis n k (i, j) = stdCn n i ⊗ₜ[ℂ] stdCk k j := by
  rw [tensorBasis_def, OrthonormalBasis.tensorProduct_apply]

theorem tensorBasis_apply' (n k : ℕ) (p : Fin n × Fin k) :
    tensorBasis n k p = stdCn n p.1 ⊗ₜ[ℂ] stdCk k p.2 :=
  tensorBasis_apply n k p.1 p.2

end StandardSpaces

/-! ### Kraus projections $P_i = \langle e_i^n | \otimes \mathds{1}_k$ and right duals -/

section KrausProjections

private theorem mapL_sum_left {H₁ H₂ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (s : Finset ι) (f : ι → H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    TensorProduct.mapL (∑ i ∈ s, f i) B = ∑ i ∈ s, TensorProduct.mapL (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, TensorProduct.mapL_add_left, ih]

private theorem mapL_sum_right {H₁ H₂ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (A : H₁ →L[ℂ] H₁) (s : Finset ι) (g : ι → H₂ →L[ℂ] H₂) :
    TensorProduct.mapL A (∑ j ∈ s, g j) = ∑ j ∈ s, TensorProduct.mapL A (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, TensorProduct.mapL_add_right, ih]

/-- The Kraus operator $P_i = \langle e_i^n | \otimes \mathds{1}_k \in
B(\mathbb{C}^n \otimes \mathbb{C}^k, \mathbb{C}^k)$ sending $u \otimes v$ to
$\langle e_i^n \mid u \rangle v$. -/
noncomputable def krausProj (n k : ℕ) (i : Fin n) :
    (Cn n ⊗[ℂ] Ck k) →L[ℂ] Ck k :=
  (TensorProduct.lidIsometry ℂ (Ck k)).toContinuousLinearMap ∘L
    TensorProduct.mapL (ketBra (1 : ℂ) (stdCn n i)) (1 : Ck k →L[ℂ] Ck k)

/-- Unfolding identity for `krausProj`. -/
theorem krausProj_def (n k : ℕ) (i : Fin n) :
    krausProj n k i = (TensorProduct.lidIsometry ℂ (Ck k)).toContinuousLinearMap ∘L
      TensorProduct.mapL (ketBra (1 : ℂ) (stdCn n i)) (1 : Ck k →L[ℂ] Ck k) := by rfl

@[simp]
theorem krausProj_tmul (n k : ℕ) (i : Fin n) (u : Cn n) (v : Ck k) :
    krausProj n k i (u ⊗ₜ[ℂ] v) = ⟪stdCn n i, u⟫_ℂ • v := by
  rw [krausProj_def, ContinuousLinearMap.comp_apply, TensorProduct.mapL_tmul, ketBra_apply,
    one_apply_eq_self]
  change TensorProduct.lidIsometry ℂ (Ck k) ((⟪stdCn n i, u⟫_ℂ * (1 : ℂ)) ⊗ₜ[ℂ] v) = _
  rw [mul_one, TensorProduct.lidIsometry_apply, TensorProduct.lid_tmul]

@[simp]
theorem krausProj_adjoint_apply (n k : ℕ) (i : Fin n) (v : Ck k) :
    (krausProj n k i).adjoint v = stdCn n i ⊗ₜ[ℂ] v := by
  refine TensorProduct.ext_iff_inner_left.mpr fun u w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, krausProj_tmul, TensorProduct.inner_tmul,
    inner_smul_left, starRingEnd_apply, Complex.star_def, inner_conj_symm]

@[simp]
theorem krausProj_comp_adjoint (n k : ℕ) (i j : Fin n) :
    krausProj n k i ∘L (krausProj n k j).adjoint = if i = j then 1 else 0 := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, krausProj_adjoint_apply, krausProj_tmul]
  split_ifs with h
  · subst h
    rw [orthonormal_iff_ite.mp (stdCn n).orthonormal i i, ite_eq_left_iff.mpr (by simp), one_smul]
    rfl
  · rw [orthonormal_iff_ite.mp (stdCn n).orthonormal i j,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), zero_smul]
    rfl

@[simp]
theorem adjoint_krausProj_comp (n k : ℕ) (i j : Fin n) :
    (krausProj n k i).adjoint ∘L krausProj n k j =
      TensorProduct.mapL (ketBra (stdCn n i) (stdCn n j)) 1 := by
  apply ContinuousLinearMap.ext
  intro z
  refine TensorProduct.inductionOn z (fun u v ↦ ?_)
    (fun x y hx hy ↦ by simp [map_add, hx, hy])
  simp [TensorProduct.smul_tmul]

theorem norm_krausProj_le (n k : ℕ) (i : Fin n) : ‖krausProj n k i‖ ≤ 1 := by
  rw [krausProj_def]
  calc ‖(TensorProduct.lidIsometry ℂ (Ck k)).toContinuousLinearMap ∘L
          TensorProduct.mapL (ketBra (1 : ℂ) (stdCn n i)) (1 : Ck k →L[ℂ] Ck k)‖
      ≤ ‖(TensorProduct.lidIsometry ℂ (Ck k)).toContinuousLinearMap‖ *
          ‖TensorProduct.mapL (ketBra (1 : ℂ) (stdCn n i)) (1 : Ck k →L[ℂ] Ck k)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖ketBra (1 : ℂ) (stdCn n i)‖ * ‖(1 : Ck k →L[ℂ] Ck k)‖) := by
        gcongr
        · exact (TensorProduct.lidIsometry ℂ (Ck k)).toLinearIsometry.norm_toContinuousLinearMap_le
        · exact TensorProduct.norm_mapL_le _ _
    _ ≤ 1 * ((‖(1 : ℂ)‖ * ‖stdCn n i‖) * 1) := by
        rw [norm_ketBra]
        gcongr
        exact ContinuousLinearMap.norm_id_le (E := Ck k)
    _ = 1 := by
        rw [norm_one, (stdCn n).norm_eq_one i]
        norm_num

/-- Completeness relation $\sum_{i=1}^n P_i^* P_i = \mathds{1}$ for `krausProj`. -/
theorem sum_adjoint_comp_krausProj (n k : ℕ) :
    (∑ i : Fin n, (krausProj n k i).adjoint ∘L krausProj n k i) =
      ContinuousLinearMap.id ℂ (Cn n ⊗[ℂ] Ck k) := by
  simp_rw [adjoint_krausProj_comp]
  rw [← mapL_sum_left Finset.univ (fun i ↦ ketBra (stdCn n i) (stdCn n i)) 1,
    sum_ketBra_orthonormalBasis (stdCn n)]
  exact TensorProduct.mapL_id_id

theorem krausProj_comp_one_mapL (n k : ℕ) (i : Fin n) (B : Ck k →L[ℂ] Ck k) :
    krausProj n k i ∘L TensorProduct.mapL 1 B = B ∘L krausProj n k i := by
  apply ContinuousLinearMap.ext
  intro z
  refine TensorProduct.inductionOn z (fun u v ↦ ?_)
    (fun x y hx hy ↦ by simp [map_add, hx, hy])
  simp [map_smul]

theorem adjoint_krausProj_comp_eq (n k : ℕ) (i : Fin n) (B : Ck k →L[ℂ] Ck k) :
    (krausProj n k i).adjoint ∘L B = TensorProduct.mapL 1 B ∘L (krausProj n k i).adjoint := by
  ext v
  simp

/-- The complementary Kraus operator $Q_j = \mathds{1}_n \otimes \langle e_j^k | \in
B(\mathbb{C}^n \otimes \mathbb{C}^k, \mathbb{C}^n)$ sending $u \otimes v$ to
$\langle e_j^k \mid v \rangle u$. -/
noncomputable def krausProjRight (n k : ℕ) (j : Fin k) :
    (Cn n ⊗[ℂ] Ck k) →L[ℂ] Cn n :=
  (TensorProduct.ridIsometry ℂ (Cn n)).toContinuousLinearMap ∘L
    TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (ketBra (1 : ℂ) (stdCk k j))

/-- Unfolding identity for `krausProjRight`. -/
theorem krausProjRight_def (n k : ℕ) (j : Fin k) :
    krausProjRight n k j = (TensorProduct.ridIsometry ℂ (Cn n)).toContinuousLinearMap ∘L
      TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (ketBra (1 : ℂ) (stdCk k j)) := by rfl

@[simp]
theorem krausProjRight_tmul (n k : ℕ) (j : Fin k) (u : Cn n) (v : Ck k) :
    krausProjRight n k j (u ⊗ₜ[ℂ] v) = ⟪stdCk k j, v⟫_ℂ • u := by
  rw [krausProjRight_def, ContinuousLinearMap.comp_apply, TensorProduct.mapL_tmul, ketBra_apply,
    one_apply_eq_self]
  change TensorProduct.ridIsometry ℂ (Cn n) (u ⊗ₜ[ℂ] (⟪stdCk k j, v⟫_ℂ * (1 : ℂ))) = _
  rw [mul_one, TensorProduct.ridIsometry_apply, TensorProduct.rid_tmul]

@[simp]
theorem krausProjRight_adjoint_apply (n k : ℕ) (j : Fin k) (u : Cn n) :
    (krausProjRight n k j).adjoint u = u ⊗ₜ[ℂ] stdCk k j := by
  refine TensorProduct.ext_iff_inner_left.mpr fun w v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, krausProjRight_tmul, TensorProduct.inner_tmul,
    inner_smul_left, starRingEnd_apply, Complex.star_def, inner_conj_symm, mul_comm]

@[simp]
theorem krausProjRight_comp_adjoint (n k : ℕ) (i j : Fin k) :
    krausProjRight n k i ∘L (krausProjRight n k j).adjoint = if i = j then 1 else 0 := by
  ext u
  simp only [ContinuousLinearMap.comp_apply, krausProjRight_adjoint_apply, krausProjRight_tmul]
  split_ifs with h
  · subst h
    rw [orthonormal_iff_ite.mp (stdCk k).orthonormal i i, ite_eq_left_iff.mpr (by simp), one_smul]
    rfl
  · rw [orthonormal_iff_ite.mp (stdCk k).orthonormal i j,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), zero_smul]
    rfl

@[simp]
theorem adjoint_krausProjRight_comp (n k : ℕ) (i j : Fin k) :
    (krausProjRight n k i).adjoint ∘L krausProjRight n k j =
      TensorProduct.mapL 1 (ketBra (stdCk k i) (stdCk k j)) := by
  apply ContinuousLinearMap.ext
  intro z
  refine TensorProduct.inductionOn z (fun u v ↦ ?_)
    (fun x y hx hy ↦ by simp [map_add, hx, hy])
  simp

theorem norm_krausProjRight_le (n k : ℕ) (j : Fin k) : ‖krausProjRight n k j‖ ≤ 1 := by
  rw [krausProjRight_def]
  calc ‖(TensorProduct.ridIsometry ℂ (Cn n)).toContinuousLinearMap ∘L
          TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (ketBra (1 : ℂ) (stdCk k j))‖
      ≤ ‖(TensorProduct.ridIsometry ℂ (Cn n)).toContinuousLinearMap‖ *
          ‖TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (ketBra (1 : ℂ) (stdCk k j))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖(1 : Cn n →L[ℂ] Cn n)‖ * ‖ketBra (1 : ℂ) (stdCk k j)‖) := by
        gcongr
        · exact (TensorProduct.ridIsometry ℂ (Cn n)).toLinearIsometry.norm_toContinuousLinearMap_le
        · exact TensorProduct.norm_mapL_le _ _
    _ ≤ 1 * (1 * (‖(1 : ℂ)‖ * ‖stdCk k j‖)) := by
        rw [norm_ketBra]
        gcongr
        exact ContinuousLinearMap.norm_id_le (E := Cn n)
    _ = 1 := by
        rw [norm_one, (stdCk k).norm_eq_one j]
        norm_num

/-- Completeness relation $\sum_{j=1}^k Q_j^* Q_j = \mathds{1}$ for `krausProjRight`. -/
theorem sum_adjoint_comp_krausProjRight (n k : ℕ) :
    (∑ j : Fin k, (krausProjRight n k j).adjoint ∘L krausProjRight n k j) =
      ContinuousLinearMap.id ℂ (Cn n ⊗[ℂ] Ck k) := by
  simp_rw [adjoint_krausProjRight_comp]
  rw [← mapL_sum_right 1 Finset.univ (fun j ↦ ketBra (stdCk k j) (stdCk k j)),
    sum_ketBra_orthonormalBasis (stdCk k)]
  exact TensorProduct.mapL_id_id

theorem krausProjRight_comp_mapL_one (n k : ℕ) (j : Fin k) (A : Cn n →L[ℂ] Cn n) :
    krausProjRight n k j ∘L TensorProduct.mapL A 1 = A ∘L krausProjRight n k j := by
  apply ContinuousLinearMap.ext
  intro z
  refine TensorProduct.inductionOn z (fun u v ↦ ?_)
    (fun x y hx hy ↦ by simp [map_add, hx, hy])
  simp [map_smul]

theorem adjoint_krausProjRight_comp_eq (n k : ℕ) (j : Fin k) (A : Cn n →L[ℂ] Cn n) :
    (krausProjRight n k j).adjoint ∘L A =
      TensorProduct.mapL A 1 ∘L (krausProjRight n k j).adjoint := by
  ext u
  simp

end KrausProjections

/-! ### Partial trace channels $\mathrm{Tr}_n \otimes \mathrm{id}_k$ and
$\mathrm{id}_n \otimes \mathrm{Tr}_k$ -/

section PartialTraces

/-- The partial trace channel $\mathrm{Tr}_n \otimes \mathrm{id}_k :
B(\mathbb{C}^n \otimes \mathbb{C}^k) \to B(\mathbb{C}^k)$ in Kraus form
$T \mapsto \sum_{i=1}^n P_i T P_i^*$. -/
noncomputable def partialTraceLeft (n k : ℕ)
    (T : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) : Ck k →L[ℂ] Ck k :=
  ∑ i : Fin n, krausProj n k i ∘L T ∘L (krausProj n k i).adjoint

/-- Unfolding identity for `partialTraceLeft`. -/
theorem partialTraceLeft_def (n k : ℕ)
    (T : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceLeft n k T =
      ∑ i : Fin n, krausProj n k i ∘L T ∘L (krausProj n k i).adjoint := by rfl

@[simp]
theorem partialTraceLeft_zero (n k : ℕ) :
    partialTraceLeft n k 0 = 0 := by
  simp [partialTraceLeft_def]

@[simp]
theorem partialTraceLeft_add (n k : ℕ)
    (T₁ T₂ : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceLeft n k (T₁ + T₂) = partialTraceLeft n k T₁ + partialTraceLeft n k T₂ := by
  simp [partialTraceLeft_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    Finset.sum_add_distrib]

@[simp]
theorem partialTraceLeft_sub (n k : ℕ)
    (T₁ T₂ : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceLeft n k (T₁ - T₂) = partialTraceLeft n k T₁ - partialTraceLeft n k T₂ := by
  simp [partialTraceLeft_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    Finset.sum_sub_distrib]

@[simp]
theorem partialTraceLeft_neg (n k : ℕ)
    (T : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceLeft n k (-T) = -partialTraceLeft n k T := by
  simp [partialTraceLeft_def]

@[simp]
theorem partialTraceLeft_smul (n k : ℕ) (c : ℂ)
    (T : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceLeft n k (c • T) = c • partialTraceLeft n k T := by
  simp [partialTraceLeft_def, Finset.smul_sum]

theorem partialTraceLeft_sum {ι : Type*} (n k : ℕ) (s : Finset ι)
    (f : ι → (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceLeft n k (∑ a ∈ s, f a) = ∑ a ∈ s, partialTraceLeft n k (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem partialTraceLeft_star (n k : ℕ)
    (T : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceLeft n k (star T) = star (partialTraceLeft n k T) := by
  simp only [partialTraceLeft_def, ContinuousLinearMap.star_eq_adjoint, map_sum,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- The partial trace $\mathrm{Tr}_n \otimes \mathrm{id}_k$ bundled as a continuous linear map. -/
noncomputable def partialTraceLeftLM (n k : ℕ) :
    ((Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) →L[ℂ] (Ck k →L[ℂ] Ck k) :=
  LinearMap.mkContinuous
    { toFun := partialTraceLeft n k
      map_add' := partialTraceLeft_add n k
      map_smul' := partialTraceLeft_smul n k }
    (n : ℝ) fun T ↦ by
      change ‖partialTraceLeft n k T‖ ≤ (n : ℝ) * ‖T‖
      rw [partialTraceLeft_def]
      calc ‖∑ i : Fin n, krausProj n k i ∘L T ∘L (krausProj n k i).adjoint‖
          ≤ ∑ i : Fin n, ‖krausProj n k i ∘L T ∘L (krausProj n k i).adjoint‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, ‖T‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 := norm_krausProj_le n k i
            have h2 : ‖(krausProj n k i).adjoint‖ ≤ 1 := by
              rw [ContinuousLinearMap.adjoint.norm_map]
              exact h1
            calc ‖krausProj n k i ∘L T ∘L (krausProj n k i).adjoint‖
                ≤ ‖krausProj n k i‖ * ‖T ∘L (krausProj n k i).adjoint‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * (‖T‖ * ‖(krausProj n k i).adjoint‖) := by
                  gcongr
                  exact ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * (‖T‖ * 1) := by gcongr
              _ = ‖T‖ := by ring
        _ = (n : ℝ) * ‖T‖ := by simp

@[simp]
theorem partialTraceLeftLM_apply (n k : ℕ)
    (T : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceLeftLM n k T = partialTraceLeft n k T := by rfl

@[simp]
theorem partialTraceLeft_mapL (n k : ℕ) (A : Cn n →L[ℂ] Cn n) (B : Ck k →L[ℂ] Ck k) :
    partialTraceLeft n k (TensorProduct.mapL A B) = opTrace A • B := by
  ext v
  simp only [partialTraceLeft_def, sum_apply, ContinuousLinearMap.comp_apply,
    krausProj_adjoint_apply, TensorProduct.mapL_tmul, krausProj_tmul, smul_apply]
  rw [← Finset.sum_smul, ← opTrace_eq_sum_orthonormalBasis (stdCn n) A]

@[simp]
theorem partialTraceLeft_one (n k : ℕ) :
    partialTraceLeft n k 1 = (n : ℂ) • (1 : Ck k →L[ℂ] Ck k) := by
  have h1 : (1 : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) =
      TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (1 : Ck k →L[ℂ] Ck k) :=
    TensorProduct.mapL_id_id.symm
  rw [h1, partialTraceLeft_mapL, opTrace_one, finrank_euclideanSpace_fin]

@[simp]
theorem partialTraceLeft_ketBra_tmul (n k : ℕ)
    (u₁ u₂ : Cn n) (v₁ v₂ : Ck k) :
    partialTraceLeft n k (ketBra (u₁ ⊗ₜ[ℂ] v₁) (u₂ ⊗ₜ[ℂ] v₂)) =
      ⟪u₂, u₁⟫_ℂ • ketBra v₁ v₂ := by
  rw [← mapL_ketBra, partialTraceLeft_mapL, opTrace_ketBra]

private theorem clm_comp_sum {E F G ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (A : F →L[ℂ] G) (s : Finset ι) (f : ι → E →L[ℂ] F) :
    A ∘L (∑ i ∈ s, f i) = ∑ i ∈ s, A ∘L f i := by
  ext z
  simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]

private theorem clm_sum_comp {E F G ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (s : Finset ι) (f : ι → F →L[ℂ] G) (A : E →L[ℂ] F) :
    (∑ i ∈ s, f i) ∘L A = ∑ i ∈ s, f i ∘L A := by
  ext z
  simp only [ContinuousLinearMap.comp_apply, sum_apply]

theorem partialTraceLeft_one_mapL_mul (n k : ℕ) (B : Ck k →L[ℂ] Ck k)
    (T : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceLeft n k (TensorProduct.mapL 1 B * T) = B * partialTraceLeft n k T := by
  rw [partialTraceLeft_def, partialTraceLeft_def]
  change (∑ i : Fin n, krausProj n k i ∘L (TensorProduct.mapL 1 B ∘L T) ∘L
      (krausProj n k i).adjoint) =
    B ∘L ∑ i : Fin n, krausProj n k i ∘L T ∘L (krausProj n k i).adjoint
  rw [clm_comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    krausProj_comp_one_mapL, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

@[simp]
theorem opTrace_partialTraceLeft (n k : ℕ)
    (T : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    opTrace (partialTraceLeft n k T) = opTrace T := by
  rw [partialTraceLeft_def, opTrace_sum]
  have hterm (i : Fin n) :
      opTrace (krausProj n k i ∘L T ∘L (krausProj n k i).adjoint) =
        opTrace (((krausProj n k i).adjoint ∘L krausProj n k i) ∘L T) := by
    rw [← ContinuousLinearMap.comp_assoc, opTrace_comp_comm, ← ContinuousLinearMap.comp_assoc]
  simp_rw [hterm]
  rw [← opTrace_sum]
  have hsum : (∑ i : Fin n, ((krausProj n k i).adjoint ∘L krausProj n k i) ∘L T) =
      (∑ i : Fin n, (krausProj n k i).adjoint ∘L krausProj n k i) ∘L T := by
    rw [clm_sum_comp]
  rw [hsum, sum_adjoint_comp_krausProj]
  rfl

/-- Positivity preservation of `partialTraceLeft`: if $0 \le X$, then
$0 \le (\mathrm{Tr}_n \otimes \mathrm{id}_k)(X)$. -/
theorem partialTraceLeft_nonneg (n k : ℕ)
    {X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)} (hX : 0 ≤ X) :
    0 ≤ partialTraceLeft n k X := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hX ⊢
  rw [partialTraceLeft_def]
  refine Finset.sum_induction _ (fun Y : Ck k →L[ℂ] Ck k ↦ Y.IsPositive)
    (fun _ _ ha hb ↦ ha.add hb) ContinuousLinearMap.isPositive_zero fun i _ ↦ ?_
  exact hX.conj_adjoint (krausProj n k i)

theorem inner_stdCk_partialTraceLeft (n k : ℕ)
    (T : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) (a b : Fin k) :
    ⟪stdCk k a, partialTraceLeft n k T (stdCk k b)⟫_ℂ =
      ∑ i : Fin n, ⟪tensorBasis n k (i, a), T (tensorBasis n k (i, b))⟫_ℂ := by
  simp only [partialTraceLeft_def, sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
    ← ContinuousLinearMap.adjoint_inner_left, krausProj_adjoint_apply, tensorBasis_apply]

/-- The complementary partial trace channel $\mathrm{id}_n \otimes \mathrm{Tr}_k :
B(\mathbb{C}^n \otimes \mathbb{C}^k) \to B(\mathbb{C}^n)$ defined by
$X \mapsto \sum_{j=1}^k Q_j X Q_j^*$. -/
noncomputable def partialTraceRight (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) : Cn n →L[ℂ] Cn n :=
  ∑ j : Fin k, krausProjRight n k j ∘L X ∘L (krausProjRight n k j).adjoint

/-- Unfolding identity for `partialTraceRight`. -/
theorem partialTraceRight_def (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceRight n k X =
      ∑ j : Fin k, krausProjRight n k j ∘L X ∘L (krausProjRight n k j).adjoint := by rfl

@[simp]
theorem partialTraceRight_zero (n k : ℕ) :
    partialTraceRight n k 0 = 0 := by
  simp [partialTraceRight_def]

@[simp]
theorem partialTraceRight_add (n k : ℕ)
    (X₁ X₂ : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceRight n k (X₁ + X₂) = partialTraceRight n k X₁ + partialTraceRight n k X₂ := by
  simp [partialTraceRight_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    Finset.sum_add_distrib]

@[simp]
theorem partialTraceRight_sub (n k : ℕ)
    (X₁ X₂ : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceRight n k (X₁ - X₂) = partialTraceRight n k X₁ - partialTraceRight n k X₂ := by
  simp [partialTraceRight_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    Finset.sum_sub_distrib]

@[simp]
theorem partialTraceRight_neg (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceRight n k (-X) = -partialTraceRight n k X := by
  simp [partialTraceRight_def]

@[simp]
theorem partialTraceRight_smul (n k : ℕ) (c : ℂ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceRight n k (c • X) = c • partialTraceRight n k X := by
  simp [partialTraceRight_def, Finset.smul_sum]

theorem partialTraceRight_sum {ι : Type*} (n k : ℕ) (s : Finset ι)
    (f : ι → (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceRight n k (∑ a ∈ s, f a) = ∑ a ∈ s, partialTraceRight n k (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem partialTraceRight_star (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceRight n k (star X) = star (partialTraceRight n k X) := by
  simp only [partialTraceRight_def, ContinuousLinearMap.star_eq_adjoint, map_sum,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- The partial trace $\mathrm{id}_n \otimes \mathrm{Tr}_k$ bundled as a continuous linear map. -/
noncomputable def partialTraceRightLM (n k : ℕ) :
    ((Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) →L[ℂ] (Cn n →L[ℂ] Cn n) :=
  LinearMap.mkContinuous
    { toFun := partialTraceRight n k
      map_add' := partialTraceRight_add n k
      map_smul' := partialTraceRight_smul n k }
    (k : ℝ) fun X ↦ by
      change ‖partialTraceRight n k X‖ ≤ (k : ℝ) * ‖X‖
      rw [partialTraceRight_def]
      calc ‖∑ j : Fin k, krausProjRight n k j ∘L X ∘L (krausProjRight n k j).adjoint‖
          ≤ ∑ j : Fin k, ‖krausProjRight n k j ∘L X ∘L (krausProjRight n k j).adjoint‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin k, ‖X‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 := norm_krausProjRight_le n k j
            have h2 : ‖(krausProjRight n k j).adjoint‖ ≤ 1 := by
              rw [ContinuousLinearMap.adjoint.norm_map]
              exact h1
            calc ‖krausProjRight n k j ∘L X ∘L (krausProjRight n k j).adjoint‖
                ≤ ‖krausProjRight n k j‖ * ‖X ∘L (krausProjRight n k j).adjoint‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * (‖X‖ * ‖(krausProjRight n k j).adjoint‖) := by
                  gcongr
                  exact ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * (‖X‖ * 1) := by gcongr
              _ = ‖X‖ := by ring
        _ = (k : ℝ) * ‖X‖ := by simp

@[simp]
theorem partialTraceRightLM_apply (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceRightLM n k X = partialTraceRight n k X := by rfl

@[simp]
theorem partialTraceRight_mapL (n k : ℕ) (A : Cn n →L[ℂ] Cn n) (B : Ck k →L[ℂ] Ck k) :
    partialTraceRight n k (TensorProduct.mapL A B) = opTrace B • A := by
  ext u
  simp only [partialTraceRight_def, sum_apply, ContinuousLinearMap.comp_apply,
    krausProjRight_adjoint_apply, TensorProduct.mapL_tmul, krausProjRight_tmul, smul_apply]
  rw [← Finset.sum_smul, ← opTrace_eq_sum_orthonormalBasis (stdCk k) B]

@[simp]
theorem partialTraceRight_one (n k : ℕ) :
    partialTraceRight n k 1 = (k : ℂ) • (1 : Cn n →L[ℂ] Cn n) := by
  have h1 : (1 : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) =
      TensorProduct.mapL (1 : Cn n →L[ℂ] Cn n) (1 : Ck k →L[ℂ] Ck k) :=
    TensorProduct.mapL_id_id.symm
  rw [h1, partialTraceRight_mapL, opTrace_one, finrank_euclideanSpace_fin]

@[simp]
theorem partialTraceRight_ketBra_tmul (n k : ℕ)
    (u₁ u₂ : Cn n) (v₁ v₂ : Ck k) :
    partialTraceRight n k (ketBra (u₁ ⊗ₜ[ℂ] v₁) (u₂ ⊗ₜ[ℂ] v₂)) =
      ⟪v₂, v₁⟫_ℂ • ketBra u₁ u₂ := by
  rw [← mapL_ketBra, partialTraceRight_mapL, opTrace_ketBra]

theorem partialTraceRight_mapL_one_mul (n k : ℕ) (A : Cn n →L[ℂ] Cn n)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    partialTraceRight n k (TensorProduct.mapL A 1 * X) = A * partialTraceRight n k X := by
  rw [partialTraceRight_def, partialTraceRight_def]
  change (∑ j : Fin k, krausProjRight n k j ∘L (TensorProduct.mapL A 1 ∘L X) ∘L
      (krausProjRight n k j).adjoint) =
    A ∘L ∑ j : Fin k, krausProjRight n k j ∘L X ∘L (krausProjRight n k j).adjoint
  rw [clm_comp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    krausProjRight_comp_mapL_one, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

@[simp]
theorem opTrace_partialTraceRight (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    opTrace (partialTraceRight n k X) = opTrace X := by
  rw [partialTraceRight_def, opTrace_sum]
  have hterm (j : Fin k) :
      opTrace (krausProjRight n k j ∘L X ∘L (krausProjRight n k j).adjoint) =
        opTrace (((krausProjRight n k j).adjoint ∘L krausProjRight n k j) ∘L X) := by
    rw [← ContinuousLinearMap.comp_assoc, opTrace_comp_comm, ← ContinuousLinearMap.comp_assoc]
  simp_rw [hterm]
  rw [← opTrace_sum]
  have hsum : (∑ j : Fin k, ((krausProjRight n k j).adjoint ∘L krausProjRight n k j) ∘L X) =
      (∑ j : Fin k, (krausProjRight n k j).adjoint ∘L krausProjRight n k j) ∘L X := by
    rw [clm_sum_comp]
  rw [hsum, sum_adjoint_comp_krausProjRight]
  rfl

/-- Duality identity (`main.tex:176`):
$\mathrm{Tr}((A \otimes \mathds{1}_k) X) =
\mathrm{Tr}_n(A (\mathrm{id}_n \otimes \mathrm{Tr}_k)(X))$. -/
theorem opTrace_mapL_one_mul (n k : ℕ) (A : Cn n →L[ℂ] Cn n)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    opTrace (TensorProduct.mapL A 1 * X) = opTrace (A * partialTraceRight n k X) := by
  rw [← opTrace_partialTraceRight n k (TensorProduct.mapL A 1 * X),
    partialTraceRight_mapL_one_mul]

/-- Positivity preservation of `partialTraceRight`: if $0 \le X$, then
$0 \le (\mathrm{id}_n \otimes \mathrm{Tr}_k)(X)$. -/
theorem partialTraceRight_nonneg (n k : ℕ)
    {X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)} (hX : 0 ≤ X) :
    0 ≤ partialTraceRight n k X := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hX ⊢
  rw [partialTraceRight_def]
  refine Finset.sum_induction _ (fun Y : Cn n →L[ℂ] Cn n ↦ Y.IsPositive)
    (fun _ _ ha hb ↦ ha.add hb) ContinuousLinearMap.isPositive_zero fun j _ ↦ ?_
  exact hX.conj_adjoint (krausProjRight n k j)

theorem inner_stdCn_partialTraceRight (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) (i j : Fin n) :
    ⟪stdCn n i, partialTraceRight n k X (stdCn n j)⟫_ℂ =
      ∑ a : Fin k, ⟪tensorBasis n k (i, a), X (tensorBasis n k (j, a))⟫_ℂ := by
  simp only [partialTraceRight_def, sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
    ← ContinuousLinearMap.adjoint_inner_left, krausProjRight_adjoint_apply, tensorBasis_apply]

end PartialTraces

/-! ### Bridge to `CStarMatrix` partial trace channels -/

section CStarMatrixBridge

/-- Canonical C⋆-algebra isomorphism
$(E \to_L E) \simeq⋆ₐ \mathrm{CStarMatrix}\,\iota\,\iota\,\mathbb{C}$
induced by a finite orthonormal basis $b$. -/
noncomputable def cstarMatrixEquivOfBasis {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : OrthonormalBasis ι ℂ E) :
    (E →L[ℂ] E) ≃⋆ₐ[ℂ] CStarMatrix ι ι ℂ :=
  (b.repr.conjStarAlgEquiv.trans (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm).trans
    CStarMatrix.ofMatrixStarAlgEquiv

theorem cstarMatrixEquivOfBasis_apply_entry {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) (i j : ι) :
    cstarMatrixEquivOfBasis b T i j = ⟪b i, T (b j)⟫_ℂ := by
  let S : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := b.repr.conjStarAlgEquiv T
  let M : Matrix ι ι ℂ := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm S
  have hM : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M = S :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).apply_symm_apply S
  have hS : S (EuclideanSpace.single j (1 : ℂ)) i = M i j := by
    rw [← hM]
    change ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M
      (EuclideanSpace.single j (1 : ℂ))).ofLp) i = M i j
    rw [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.single, PiLp.ofLp_single,
      Matrix.mulVec_single]
    simp [Matrix.col_apply]
  have hL : cstarMatrixEquivOfBasis b T i j = M i j := by rfl
  rw [hL, ← hS]
  change (b.repr (T (b.repr.symm (EuclideanSpace.single j (1 : ℂ))))) i = _
  rw [OrthonormalBasis.repr_symm_single, OrthonormalBasis.repr_apply_apply]

/-- Bridge connecting `partialTraceLeft` on `Cn n ⊗[ℂ] Ck k` with
`QuantumInformation.QuantumChannel.partialTraceLeft (Fin n) (Fin k)` on `CStarMatrix`. -/
theorem cstarMatrix_partialTraceLeft (n k : ℕ)
    (T : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    cstarMatrixEquivOfBasis (stdCk k) (partialTraceLeft n k T) =
      QuantumInformation.QuantumChannel.partialTraceLeft (Fin n) (Fin k)
        (cstarMatrixEquivOfBasis (tensorBasis n k) T) := by
  ext a b
  rw [cstarMatrixEquivOfBasis_apply_entry,
    QuantumInformation.QuantumChannel.partialTraceLeft_apply, CStarMatrix.partialTraceLeftCP_apply,
    inner_stdCk_partialTraceLeft]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cstarMatrixEquivOfBasis_apply_entry]

/-- Bridge connecting `partialTraceRight` on `Cn n ⊗[ℂ] Ck k` with
`QuantumInformation.QuantumChannel.partialTraceRight (Fin n) (Fin k)` on `CStarMatrix`. -/
theorem cstarMatrix_partialTraceRight (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    cstarMatrixEquivOfBasis (stdCn n) (partialTraceRight n k X) =
      QuantumInformation.QuantumChannel.partialTraceRight (Fin n) (Fin k)
        (cstarMatrixEquivOfBasis (tensorBasis n k) X) := by
  ext i j
  rw [cstarMatrixEquivOfBasis_apply_entry,
    QuantumInformation.QuantumChannel.partialTraceRight_apply,
    CStarMatrix.partialTraceRightCP_apply, inner_stdCn_partialTraceRight]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [cstarMatrixEquivOfBasis_apply_entry]

end CStarMatrixBridge

/-! ### Operator system $S = B(\mathbb{C}^n) \otimes \mathds{1}_k$ and Eq. (2.1) -/

section PartialTraceOperatorSystem

/-- The quantum confusability graph $S = \mathrm{span}\{P_i^* P_j \mid i, j\} =
B(\mathbb{C}^n) \otimes \mathds{1}_k$ of the partial trace channel
$\mathrm{Tr}_n \otimes \mathrm{id}_k$. -/
noncomputable def partialTraceSystem (n k : ℕ) :
    OperatorSubsystem ((Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :=
  krausOperatorSystem (krausProj n k) (sum_adjoint_comp_krausProj n k)

/-- Unfolding identity for `partialTraceSystem`. -/
theorem partialTraceSystem_def (n k : ℕ) :
    partialTraceSystem n k =
      krausOperatorSystem (krausProj n k) (sum_adjoint_comp_krausProj n k) := by rfl

/-- Characterization of $S = B(\mathbb{C}^n) \otimes \mathds{1}_k$ (`main.tex:170`): an operator
belongs to `partialTraceSystem n k` iff it has the form $A \otimes \mathds{1}_k$. -/
@[simp]
theorem mem_partialTraceSystem_iff (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    X ∈ partialTraceSystem n k ↔
      ∃ A : Cn n →L[ℂ] Cn n, TensorProduct.mapL A 1 = X := by
  rw [partialTraceSystem_def, mem_krausOperatorSystem_iff]
  constructor
  · intro hX
    refine Submodule.span_induction ?_ ⟨0, by simp⟩
      (fun U V _ _ ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ↦
        ⟨A₁ + A₂, by rw [TensorProduct.mapL_add_left, hA₁, hA₂]⟩)
      (fun c U _ ⟨A, hA⟩ ↦ ⟨c • A, by rw [TensorProduct.mapL_smul_left, hA]⟩) hX
    rintro _ ⟨i, j, rfl⟩
    exact ⟨ketBra (stdCn n i) (stdCn n j), (adjoint_krausProj_comp n k i j).symm⟩
  · rintro ⟨A, rfl⟩
    have hA := eq_sum_ketBra_orthonormalBasis (stdCn n) (stdCn n) A
    rw [show TensorProduct.mapL A (1 : Ck k →L[ℂ] Ck k) =
        TensorProduct.mapL (∑ i, ∑ j, ⟪stdCn n i, A (stdCn n j)⟫_ℂ •
          ketBra (stdCn n i) (stdCn n j)) 1 from congrArg (TensorProduct.mapL · 1) hA]
    rw [mapL_sum_left]
    refine sum_mem fun i _ ↦ ?_
    rw [mapL_sum_left]
    refine sum_mem fun j _ ↦ ?_
    rw [TensorProduct.mapL_smul_left, ← adjoint_krausProj_comp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, rfl⟩)

theorem mapL_one_mem_partialTraceSystem (n k : ℕ) (A : Cn n →L[ℂ] Cn n) :
    TensorProduct.mapL A 1 ∈ partialTraceSystem n k :=
  (mem_partialTraceSystem_iff n k (TensorProduct.mapL A 1)).mpr ⟨A, rfl⟩

theorem hilbertSchmidtInner_mapL_one (n k : ℕ) (A : Cn n →L[ℂ] Cn n)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    hilbertSchmidtInner (TensorProduct.mapL A 1) X =
      hilbertSchmidtInner A (partialTraceRight n k X) := by
  rw [hilbertSchmidtInner_def, hilbertSchmidtInner_def]
  have hstar : star (TensorProduct.mapL A (1 : Ck k →L[ℂ] Ck k)) =
      TensorProduct.mapL (star A) (1 : Ck k →L[ℂ] Ck k) := by
    change (TensorProduct.mapL A (1 : Ck k →L[ℂ] Ck k)).adjoint =
      TensorProduct.mapL A.adjoint 1
    rw [TensorProduct.adjoint_mapL, ContinuousLinearMap.adjoint_one]
  rw [hstar, opTrace_mapL_one_mul]

/-- Characterization of the Hilbert–Schmidt orthogonal complement $S^\perp$ (`main.tex:180`,
Eq. (2.1)): $X \in S^\perp$ if and only if $(\mathrm{id}_n \otimes \mathrm{Tr}_k)(X) = 0$. -/
theorem mem_hsOrthogonal_partialTraceSystem_iff (n k : ℕ)
    (X : (Cn n ⊗[ℂ] Ck k) →L[ℂ] (Cn n ⊗[ℂ] Ck k)) :
    X ∈ hsOrthogonal (partialTraceSystem n k).carrier ↔
      partialTraceRight n k X = 0 := by
  rw [mem_hsOrthogonal_iff]
  constructor
  · intro h
    refine eq_zero_of_forall_hilbertSchmidtInner_eq_zero fun A ↦ ?_
    rw [← hilbertSchmidtInner_mapL_one]
    exact h _ (mapL_one_mem_partialTraceSystem n k A)
  · intro h Y hY
    obtain ⟨A, rfl⟩ := (mem_partialTraceSystem_iff n k Y).mp hY
    rw [hilbertSchmidtInner_mapL_one, h, hilbertSchmidtInner_zero_right]

end PartialTraceOperatorSystem

end Papers.arxiv_2408_16858
