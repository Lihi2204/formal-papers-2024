module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Gilad Gour, Xin Wang, Lei
   Zhang, Chenghong Zhu, "Physical Implementability for Reversible Magic State Manipulation",
   arXiv:2405.17356, https://arxiv.org/abs/2405.17356. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order

import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Linear Maps on Operators and the Choi–Jamiołkowski Representation

Formalization of the linear-map and Choi–Jamiołkowski preliminaries from Section 2
(`sec:preliminary`, `main.tex:561`) of Yu-Ao Chen, Gilad Gour, Xin Wang, Lei Zhang, and
Chenghong Zhu, *Physical Implementability for Reversible Magic State Manipulation*
(`arXiv:2405.17356`).

## Main definitions

* `IsHermitianPreserving`, `IsPositiveMap`, `IsTracePreserving`, `IsCompletelyPositive`,
  `IsHPTP`, `IsCPTP`: standard structural classes of linear maps on complex matrices.
* `tensorIdMap`: the extended linear map `id_κ ⊗ 𝒩` acting on bipartite matrices.
* `choiMatrix` and `ofChoiMatrix`: the Choi–Jamiołkowski isomorphism between linear maps
  `Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ` and bipartite operators `Matrix (ιA × ιB) (ιA × ιB) ℂ`.
* `depolarizingMap`: the completely depolarizing channel `X ↦ Tr(X) • (I / d_B)`.

## Main results

* `ofChoiMatrix_choiMatrix`, `choiMatrix_ofChoiMatrix`: inverse laws of the Choi isomorphism.
* `trace_kronecker_transpose_choiMatrix`: `Tr[(Xᵀ ⊗ Y) J_𝒩] = Tr[Y 𝒩(X)]`.
* `isHermitianPreserving_iff_choiMatrix_isHermitian`: `𝒩` is HP iff `J_𝒩` is Hermitian.
* `isTracePreserving_iff_partialTraceRight_choiMatrix`: `𝒩` is TP iff `Tr_B(J_𝒩) = I_A`.
* `isCompletelyPositive_iff_choiMatrix_posSemidef`: Choi's theorem (`𝒩` is CP iff `J_𝒩 ⪰ 0`).
* `posSemidef_iff_forall_unit_pureState`: positive semidefiniteness via pure-state expectation
  values `Tr[X |ψ⟩⟨ψ|] ≥ 0`.
-/

public section

namespace Papers.arxiv_2405_17356

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

variable {ιA ιB κ : Type*}

/-! ### Linear map properties -/

/-- A linear map `𝒩` is **Hermitian-preserving (HP)** if it maps every Hermitian matrix to a
Hermitian matrix (`main.tex:561`). -/
def IsHermitianPreserving (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) : Prop :=
  ∀ X : Matrix ιA ιA ℂ, X.IsHermitian → (N X).IsHermitian

/-- Characterization of `IsHermitianPreserving`. -/
theorem isHermitianPreserving_iff {N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} :
    IsHermitianPreserving N ↔ ∀ X : Matrix ιA ιA ℂ, X.IsHermitian → (N X).IsHermitian :=
  Iff.rfl

/-- A linear map `𝒩` is **positive** if it maps every positive semidefinite matrix to a positive
semidefinite matrix (`main.tex:561`). -/
def IsPositiveMap (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) : Prop :=
  ∀ X : Matrix ιA ιA ℂ, X.PosSemidef → (N X).PosSemidef

/-- Characterization of `IsPositiveMap`. -/
theorem isPositiveMap_iff {N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} :
    IsPositiveMap N ↔ ∀ X : Matrix ιA ιA ℂ, X.PosSemidef → (N X).PosSemidef :=
  Iff.rfl

/-- A linear map `𝒩` is **trace-preserving (TP)** if `(𝒩 X).trace = X.trace` for all `X`
(`main.tex:561`). -/
def IsTracePreserving [Fintype ιA] [Fintype ιB]
    (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) : Prop :=
  ∀ X : Matrix ιA ιA ℂ, (N X).trace = X.trace

/-- Characterization of `IsTracePreserving`. -/
theorem isTracePreserving_iff [Fintype ιA] [Fintype ιB]
    {N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} :
    IsTracePreserving N ↔ ∀ X : Matrix ιA ιA ℂ, (N X).trace = X.trace :=
  Iff.rfl

/-- The extended linear map `id_κ ⊗ 𝒩` acting on bipartite matrices `Matrix (κ × ιA) (κ × ιA) ℂ`
by applying `𝒩` to each `(r, r')`-block. -/
noncomputable def tensorIdMap (κ : Type*) (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    Matrix (κ × ιA) (κ × ιA) ℂ →ₗ[ℂ] Matrix (κ × ιB) (κ × ιB) ℂ where
  toFun ρ := Matrix.of fun p q => N (Matrix.of fun i j => ρ (p.1, i) (q.1, j)) p.2 q.2
  map_add' ρ σ := by
    ext ⟨r, k⟩ ⟨r', k'⟩
    have hfun : (Matrix.of fun i j => (ρ + σ) (r, i) (r', j)) =
        (Matrix.of fun i j => ρ (r, i) (r', j)) + (Matrix.of fun i j => σ (r, i) (r', j)) := by
      ext i j; rfl
    dsimp only [Matrix.of_apply, Matrix.add_apply]
    rw [show (Matrix.of fun i j => ρ (r, i) (r', j) + σ (r, i) (r', j)) =
        (Matrix.of fun i j => ρ (r, i) (r', j)) + (Matrix.of fun i j => σ (r, i) (r', j))
        from hfun, map_add, Matrix.add_apply]
  map_smul' c ρ := by
    ext ⟨r, k⟩ ⟨r', k'⟩
    have hfun : (Matrix.of fun i j => (c • ρ) (r, i) (r', j)) =
        c • (Matrix.of fun i j => ρ (r, i) (r', j)) := by
      ext i j; rfl
    dsimp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    rw [show (Matrix.of fun i j => c • ρ (r, i) (r', j)) =
        c • (Matrix.of fun i j => ρ (r, i) (r', j)) from hfun, map_smul, Matrix.smul_apply]

/-- Entry evaluation of `tensorIdMap`. -/
theorem tensorIdMap_apply (κ : Type*) (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (ρ : Matrix (κ × ιA) (κ × ιA) ℂ) (r r' : κ) (k k' : ιB) :
    tensorIdMap κ N ρ (r, k) (r', k') =
      N (Matrix.of fun i j => ρ (r, i) (r', j)) k k' := by rfl

/-- Action of `id_κ ⊗ 𝒩` on a Kronecker product `M ⊗ₖ X`. -/
theorem tensorIdMap_kronecker (κ : Type*) (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (M : Matrix κ κ ℂ) (X : Matrix ιA ιA ℂ) :
    tensorIdMap κ N (M ⊗ₖ X) = M ⊗ₖ N X := by
  ext ⟨r, k⟩ ⟨r', k'⟩
  rw [tensorIdMap_apply, kroneckerMap_apply]
  have hfun : (Matrix.of fun i j => (M ⊗ₖ X) (r, i) (r', j)) = M r r' • X := by
    ext i j; simp [kroneckerMap_apply]
  rw [hfun, map_smul, Matrix.smul_apply, smul_eq_mul]

/-- Additivity of `tensorIdMap` in the linear map argument. -/
theorem tensorIdMap_add (κ : Type*) (N₁ N₂ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (ρ : Matrix (κ × ιA) (κ × ιA) ℂ) :
    tensorIdMap κ (N₁ + N₂) ρ = tensorIdMap κ N₁ ρ + tensorIdMap κ N₂ ρ := by
  ext ⟨r, k⟩ ⟨r', k'⟩; rfl

/-- Scalar homogeneity of `tensorIdMap` in the linear map argument. -/
theorem tensorIdMap_smul (κ : Type*) (c : ℂ) (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (ρ : Matrix (κ × ιA) (κ × ιA) ℂ) :
    tensorIdMap κ (c • N) ρ = c • tensorIdMap κ N ρ := by
  ext ⟨r, k⟩ ⟨r', k'⟩; rfl

/-- Subtraction law of `tensorIdMap` in the linear map argument. -/
theorem tensorIdMap_sub (κ : Type*) (N₁ N₂ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (ρ : Matrix (κ × ιA) (κ × ιA) ℂ) :
    tensorIdMap κ (N₁ - N₂) ρ = tensorIdMap κ N₁ ρ - tensorIdMap κ N₂ ρ := by
  ext ⟨r, k⟩ ⟨r', k'⟩; rfl

/-- A linear map `𝒩` is **completely positive (CP)** if `id_{Fin k} ⊗ 𝒩` preserves positive
semidefiniteness for every reference dimension `k : ℕ` (`main.tex:561`). -/
def IsCompletelyPositive (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) : Prop :=
  ∀ (k : ℕ) (ρ : Matrix (Fin k × ιA) (Fin k × ιA) ℂ),
    ρ.PosSemidef → (tensorIdMap (Fin k) N ρ).PosSemidef

/-- Characterization of `IsCompletelyPositive`. -/
theorem isCompletelyPositive_iff {N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} :
    IsCompletelyPositive N ↔
      ∀ (k : ℕ) (ρ : Matrix (Fin k × ιA) (Fin k × ιA) ℂ),
        ρ.PosSemidef → (tensorIdMap (Fin k) N ρ).PosSemidef :=
  Iff.rfl

/-- A linear map is **HPTP** if it is Hermitian-preserving and trace-preserving (`main.tex:695`). -/
structure IsHPTP [Fintype ιA] [Fintype ιB]
    (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) : Prop where
  /-- The map is Hermitian-preserving. -/
  isHermitianPreserving : IsHermitianPreserving N
  /-- The map is trace-preserving. -/
  isTracePreserving : IsTracePreserving N

/-- A linear map is **CPTP** (a quantum channel) if it is completely positive and
trace-preserving (`main.tex:561`, `main.tex:575`). -/
structure IsCPTP [Fintype ιA] [Fintype ιB]
    (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) : Prop where
  /-- The map is completely positive. -/
  isCompletelyPositive : IsCompletelyPositive N
  /-- The map is trace-preserving. -/
  isTracePreserving : IsTracePreserving N

/-- Every completely positive map is positive. -/
theorem IsCompletelyPositive.isPositiveMap {N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ}
    (hN : IsCompletelyPositive N) : IsPositiveMap N := by
  intro X hX
  let e : Fin 1 × ιA ≃ ιA := Equiv.uniqueProd ιA (Fin 1)
  let eB : ιB ≃ Fin 1 × ιB := (Equiv.uniqueProd ιB (Fin 1)).symm
  have hρ : (X.submatrix e e).PosSemidef := hX.submatrix e
  have hmap := (hN 1 (X.submatrix e e) hρ).submatrix eB
  have heq : N X = (tensorIdMap (Fin 1) N (X.submatrix e e)).submatrix eB eB := by
    ext k l
    simp only [submatrix_apply, e, eB]
    rfl
  rw [heq]
  exact hmap

/-- Every positive map on finite-dimensional matrices is Hermitian-preserving. -/
theorem IsPositiveMap.isHermitianPreserving [Finite ιA]
    {N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} (hN : IsPositiveMap N) :
    IsHermitianPreserving N := by
  intro X hX
  classical
  have : Fintype ιA := Fintype.ofFinite ιA
  let U : Matrix ιA ιA ℂ := (hX.eigenvectorUnitary : Matrix ιA ιA ℂ)
  let lamPos : ιA → ℂ := fun i => ((max (hX.eigenvalues i) 0 : ℝ) : ℂ)
  let lamNeg : ιA → ℂ := fun i => ((max (-hX.eigenvalues i) 0 : ℝ) : ℂ)
  let Xpos : Matrix ιA ιA ℂ := U * diagonal lamPos * Uᴴ
  let Xneg : Matrix ιA ιA ℂ := U * diagonal lamNeg * Uᴴ
  have hXpos : Xpos.PosSemidef := by
    have hd : (diagonal lamPos).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (le_max_right _ _)
    exact hd.mul_mul_conjTranspose_same U
  have hXneg : Xneg.PosSemidef := by
    have hd : (diagonal lamNeg).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (le_max_right _ _)
    exact hd.mul_mul_conjTranspose_same U
  have hdiff : X = Xpos - Xneg := by
    have hdiag : diagonal (RCLike.ofReal ∘ hX.eigenvalues) = diagonal lamPos - diagonal lamNeg := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
          Matrix.sub_apply, lamPos, lamNeg]
        rw [← Complex.ofReal_sub]
        congr 1
        rcases le_total (hX.eigenvalues i) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      · simp [diagonal_apply_ne _ hij]
    calc X = U * diagonal (RCLike.ofReal ∘ hX.eigenvalues) * Uᴴ := by
            simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose]
              using hX.spectral_theorem
      _ = U * (diagonal lamPos - diagonal lamNeg) * Uᴴ := by rw [hdiag]
      _ = Xpos - Xneg := by simp only [Xpos, Xneg, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff, map_sub]
  exact (hN Xpos hXpos).isHermitian.sub (hN Xneg hXneg).isHermitian

/-- Every CPTP map is HPTP. -/
theorem IsCPTP.isHPTP [Fintype ιA] [Fintype ιB]
    {N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} (hN : IsCPTP N) : IsHPTP N :=
  ⟨hN.1.isPositiveMap.isHermitianPreserving, hN.2⟩

/-- Reindexing the auxiliary space of `tensorIdMap`. -/
theorem tensorIdMap_submatrix {κ₁ κ₂ : Type*} (e : κ₁ → κ₂)
    (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) (ρ : Matrix (κ₂ × ιA) (κ₂ × ιA) ℂ) :
    tensorIdMap κ₁ N (ρ.submatrix (Prod.map e id) (Prod.map e id)) =
      (tensorIdMap κ₂ N ρ).submatrix (Prod.map e id) (Prod.map e id) := by
  ext ⟨r, k⟩ ⟨r', k'⟩
  rfl

/-- A completely positive map preserves positive semidefiniteness when tensored with the identity on
any finite reference system `κ`. -/
theorem IsCompletelyPositive.map_posSemidef_tensor [Finite κ]
    {N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ} (hN : IsCompletelyPositive N)
    {ρ : Matrix (κ × ιA) (κ × ιA) ℂ} (hρ : ρ.PosSemidef) :
    (tensorIdMap κ N ρ).PosSemidef := by
  have : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  have h1 : (ρ.submatrix (Prod.map e.symm id) (Prod.map e.symm id)).PosSemidef :=
    hρ.submatrix _
  have h2 := (hN (Fintype.card κ) _ h1).submatrix (Prod.map e id)
  convert h2 using 1
  ext ⟨r, k⟩ ⟨r', k'⟩
  simp [tensorIdMap_apply]

/-! ### Choi–Jamiołkowski isomorphism -/

/-- The **Choi representation** `𝒥_𝒩 = ∑_{i, j} |i⟩⟨j| ⊗ 𝒩(|i⟩⟨j|)` of a linear map `𝒩`
(`main.tex:561`, `main.tex:606`). -/
noncomputable def choiMatrix [DecidableEq ιA]
    (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) : Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  fun p q => N (Matrix.single p.1 q.1 1) p.2 q.2

/-- Entry evaluation of `choiMatrix`. -/
theorem choiMatrix_apply [DecidableEq ιA] (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ)
    (i j : ιA) (k l : ιB) :
    choiMatrix N (i, k) (j, l) = N (Matrix.single i j 1) k l := by rfl

/-- Additivity of `choiMatrix`. -/
theorem choiMatrix_add [DecidableEq ιA] (N₁ N₂ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    choiMatrix (N₁ + N₂) = choiMatrix N₁ + choiMatrix N₂ := by
  ext ⟨i, k⟩ ⟨j, l⟩; rfl

/-- Subtraction law of `choiMatrix`. -/
theorem choiMatrix_sub [DecidableEq ιA] (N₁ N₂ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    choiMatrix (N₁ - N₂) = choiMatrix N₁ - choiMatrix N₂ := by
  ext ⟨i, k⟩ ⟨j, l⟩; rfl

/-- Scalar homogeneity of `choiMatrix`. -/
theorem choiMatrix_smul [DecidableEq ιA] (c : ℂ) (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    choiMatrix (c • N) = c • choiMatrix N := by
  ext ⟨i, k⟩ ⟨j, l⟩; rfl

/-- The Choi matrix of the zero map is zero. -/
theorem choiMatrix_zero [DecidableEq ιA] :
    choiMatrix (0 : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩; rfl

/-- Finite sum law of `choiMatrix`. -/
theorem choiMatrix_sum [DecidableEq ιA] {α : Type*} (s : Finset α)
    (N : α → Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    choiMatrix (∑ a ∈ s, N a) = ∑ a ∈ s, choiMatrix (N a) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [choiMatrix_apply, Matrix.sum_apply]

/-- The inverse Choi–Jamiołkowski map: given `J ∈ ℒ(ℋ_A ⊗ ℋ_B)`, defines the linear map
`X ↦ Tr_A[(Xᵀ ⊗ I_B) · J]` (`main.tex:876`, `main.tex:1011`). -/
noncomputable def ofChoiMatrix [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (J : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ where
  toFun X := partialTraceLeft ((Xᵀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) * J)
  map_add' X Y := by
    have hkr : (X + Y)ᵀ ⊗ₖ (1 : Matrix ιB ιB ℂ) =
        Xᵀ ⊗ₖ (1 : Matrix ιB ιB ℂ) + Yᵀ ⊗ₖ (1 : Matrix ιB ιB ℂ) := by
      ext ⟨i, k⟩ ⟨j, l⟩
      simp [kroneckerMap_apply, add_mul]
    rw [hkr, Matrix.add_mul, partialTraceLeft_add]
  map_smul' c X := by
    rw [transpose_smul, smul_kronecker, Matrix.smul_mul, partialTraceLeft_smul, RingHom.id_apply]

/-- Explicit entry formula for `ofChoiMatrix`. -/
theorem ofChoiMatrix_apply [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (J : Matrix (ιA × ιB) (ιA × ιB) ℂ) (X : Matrix ιA ιA ℂ) (k l : ιB) :
    ofChoiMatrix J X k l = ∑ i, ∑ j, X i j * J (i, k) (j, l) := by
  change partialTraceLeft ((Xᵀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) * J) k l = _
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    transpose_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- Partial-trace formula for `ofChoiMatrix`. -/
theorem ofChoiMatrix_eq_partialTraceLeft [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (J : Matrix (ιA × ιB) (ιA × ιB) ℂ) (X : Matrix ιA ιA ℂ) :
    ofChoiMatrix J X = partialTraceLeft ((Xᵀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) * J) := by rfl

/-- Additivity of `ofChoiMatrix`. -/
theorem ofChoiMatrix_add [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (J₁ J₂ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    ofChoiMatrix (J₁ + J₂) = ofChoiMatrix J₁ + ofChoiMatrix J₂ := by
  ext X k l
  simp [ofChoiMatrix_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction law of `ofChoiMatrix`. -/
theorem ofChoiMatrix_sub [Fintype ιA] [Fintype ιB] [DecidableEq ιB]
    (J₁ J₂ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    ofChoiMatrix (J₁ - J₂) = ofChoiMatrix J₁ - ofChoiMatrix J₂ := by
  ext X k l
  simp [ofChoiMatrix_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `ofChoiMatrix`. -/
theorem ofChoiMatrix_smul [Fintype ιA] [Fintype ιB] [DecidableEq ιB] (c : ℂ)
    (J : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    ofChoiMatrix (c • J) = c • ofChoiMatrix J := by
  ext X k l
  simp only [ofChoiMatrix_apply, Matrix.smul_apply, smul_eq_mul, LinearMap.smul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Every matrix decomposes as `X = ∑ i, ∑ j, X i j • single i j 1`. -/
private theorem matrix_eq_sum_single [Fintype ιA] [DecidableEq ιA] (X : Matrix ιA ιA ℂ) :
    X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a (fun i _ hi => by
    exact Finset.sum_eq_zero fun j _ => by simp [hi]) (by simp)]
  rw [Finset.sum_eq_single b (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- Recovering a linear map from its Choi matrix: `ofChoiMatrix (choiMatrix 𝒩) = 𝒩`. -/
theorem ofChoiMatrix_choiMatrix [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    ofChoiMatrix (choiMatrix N) = N := by
  ext X k l
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [ofChoiMatrix_apply, choiMatrix_apply, map_sum, map_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The Choi matrix of `ofChoiMatrix J` is `J`. -/
theorem choiMatrix_ofChoiMatrix [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (J : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    choiMatrix (ofChoiMatrix J) = J := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [choiMatrix_apply, ofChoiMatrix_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i (fun a _ ha => by
    exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]) (by simp)]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- Injectivity of the Choi representation. -/
theorem choiMatrix_injective [Finite ιA] [DecidableEq ιA] [Finite ιB] :
    Function.Injective (choiMatrix (ιA := ιA) (ιB := ιB)) := by
  classical
  have : Fintype ιA := Fintype.ofFinite ιA
  have : Fintype ιB := Fintype.ofFinite ιB
  intro N₁ N₂ h
  rw [← ofChoiMatrix_choiMatrix N₁, ← ofChoiMatrix_choiMatrix N₂, h]

/-- Left multiplication by `1 ⊗ Y` passes through `partialTraceLeft`. -/
private theorem partialTraceLeft_one_kronecker_mul [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (Y : Matrix ιB ιB ℂ) (Z : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    partialTraceLeft (((1 : Matrix ιA ιA ℂ) ⊗ₖ Y) * Z) = Y * partialTraceLeft Z := by
  ext k l
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  trans ∑ i : ιA, ∑ b : ιB, Y k b * Z (i, b) (i, l)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun a _ ha => by
      exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]) (by simp)]
    simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]

/-- Fundamental Choi trace identity: `Tr[(Xᵀ ⊗ Y) 𝒥_𝒩] = Tr[Y · 𝒩(X)]`
(`main.tex:624-625`, `main.tex:673`). -/
theorem trace_kronecker_transpose_choiMatrix [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    ((Xᵀ ⊗ₖ Y) * choiMatrix N).trace = (Y * N X).trace := by
  classical
  have h1 : (Xᵀ ⊗ₖ Y) = ((1 : Matrix ιA ιA ℂ) ⊗ₖ Y) * (Xᵀ ⊗ₖ (1 : Matrix ιB ιB ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [h1, Matrix.mul_assoc, ← trace_partialTraceLeft, partialTraceLeft_one_kronecker_mul,
    ← ofChoiMatrix_eq_partialTraceLeft, ofChoiMatrix_choiMatrix]

/-- Applying `id_A ⊗ 𝒩` to the maximally entangled state yields the normalized Choi state:
`(id_A ⊗ 𝒩)(|Φ_A⟩⟨Φ_A|) = |ιA|⁻¹ • 𝒥_𝒩`. -/
theorem tensorIdMap_pureState_maxEntangled [Fintype ιA] [DecidableEq ιA]
    (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    tensorIdMap ιA N (pureState (maxEntangled ιA)) =
      ((Fintype.card ιA : ℂ)⁻¹) • choiMatrix N := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have hc : (((Real.sqrt (Fintype.card ιA))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Fintype.card ιA))⁻¹ : ℝ) : ℂ) = (Fintype.card ιA : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; rfl
  have hblock : (Matrix.of fun a b => pureState (maxEntangled ιA) (i, a) (j, b)) =
      ((Fintype.card ιA : ℂ)⁻¹) • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.of_apply, pureState_apply, maxEntangled_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, Complex.star_def]
    by_cases ha : i = a <;> by_cases hb : j = b
    · simp only [ha, hb, ite_true, and_self, mul_one, Complex.conj_ofReal]
      exact hc
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  simp only [tensorIdMap_apply, hblock, map_smul, Matrix.smul_apply, smul_eq_mul, choiMatrix_apply]

/-! ### Characterizations via the Choi matrix -/

/-- A linear map `𝒩` is Hermitian-preserving iff its Choi matrix `𝒥_𝒩` is Hermitian
(`main.tex:645`). -/
theorem isHermitianPreserving_iff_choiMatrix_isHermitian [Finite ιA] [DecidableEq ιA] [Finite ιB]
    (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    IsHermitianPreserving N ↔ (choiMatrix N).IsHermitian := by
  classical
  have : Fintype ιA := Fintype.ofFinite ιA
  have : Fintype ιB := Fintype.ofFinite ιB
  constructor
  · intro hHP
    have hconj (X : Matrix ιA ιA ℂ) : N Xᴴ = (N X)ᴴ := by
      have hdecomp : ∃ H S : Matrix ιA ιA ℂ,
          H.IsHermitian ∧ S.IsHermitian ∧ X = H + Complex.I • S := by
        refine ⟨((2 : ℂ)⁻¹) • (X + Xᴴ), ((2 * Complex.I)⁻¹) • (X - Xᴴ), ?_, ?_, ?_⟩
        · change (((2 : ℂ)⁻¹) • (X + Xᴴ))ᴴ = ((2 : ℂ)⁻¹) • (X + Xᴴ)
          rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
          have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
          rw [h2, add_comm]
        · change (((2 * Complex.I)⁻¹) • (X - Xᴴ))ᴴ = ((2 * Complex.I)⁻¹) • (X - Xᴴ)
          rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
          have h2i : star ((2 * Complex.I)⁻¹) = -((2 * Complex.I)⁻¹) := by simp
          rw [h2i, neg_smul, ← smul_neg, neg_sub]
        · ext a b
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
          field_simp [hI]
          ring
      obtain ⟨H, S, hH, hS, hX⟩ := hdecomp
      have hX' : Xᴴ = H - Complex.I • S := by
        calc Xᴴ = (H + Complex.I • S)ᴴ := by rw [hX]
          _ = Hᴴ + star Complex.I • Sᴴ := by rw [conjTranspose_add, conjTranspose_smul]
          _ = H + (-Complex.I) • S := by rw [hH.eq, hS.eq, Complex.star_def, Complex.conj_I]
          _ = H - Complex.I • S := by rw [neg_smul, sub_eq_add_neg]
      calc N Xᴴ = N H - Complex.I • N S := by rw [hX', map_sub, map_smul]
        _ = (N H)ᴴ + star Complex.I • (N S)ᴴ := by
            rw [(hHP H hH).eq, (hHP S hS).eq, Complex.star_def, Complex.conj_I, neg_smul,
              sub_eq_add_neg]
        _ = (N H + Complex.I • N S)ᴴ := by rw [conjTranspose_add, conjTranspose_smul]
        _ = (N X)ᴴ := by rw [← map_smul, ← map_add, ← hX]
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [conjTranspose_apply, choiMatrix_apply]
    have hsingle : (Matrix.single j i (1 : ℂ))ᴴ = Matrix.single i j 1 := by
      simp [conjTranspose_single]
    have h := congr_fun (congr_fun (hconj (Matrix.single j i 1)) k) l
    rw [hsingle, conjTranspose_apply] at h
    exact h.symm
  · intro hJ X hX
    rw [← ofChoiMatrix_choiMatrix N]
    ext k l
    simp only [conjTranspose_apply, ofChoiMatrix_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hXij : star (X j i) = X i j := by
      simpa [conjTranspose_apply] using congr_fun (congr_fun hX.eq i) j
    have hJij : star (choiMatrix N (j, l) (i, k)) = choiMatrix N (i, k) (j, l) := by
      simpa [conjTranspose_apply] using congr_fun (congr_fun hJ.eq (i, k)) (j, l)
    rw [hXij, hJij, mul_comm]

/-- Trace of a single-entry matrix `single i j 1`. -/
private theorem trace_single_one [Fintype ιA] [DecidableEq ιA] (i j : ιA) :
    (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
    simp
  · rw [ite_eq_right hij]
    exact Finset.sum_eq_zero fun a _ => by
      by_cases h : i = a
      · subst h; simp [Ne.symm hij]
      · simp [h]

/-- A linear map `𝒩` is trace-preserving iff `Tr_B(𝒥_𝒩) = I_A` (`main.tex:874`, `main.tex:995`). -/
theorem isTracePreserving_iff_partialTraceRight_choiMatrix [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    IsTracePreserving N ↔ partialTraceRight (choiMatrix N) = 1 := by
  constructor
  · intro hTP
    ext i j
    simp only [partialTraceRight_apply, choiMatrix_apply, Matrix.one_apply]
    have h := hTP (Matrix.single i j 1)
    rw [trace_single_one] at h
    exact h
  · intro hpt X
    rw [matrix_eq_sum_single X, map_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_smul, trace_smul, smul_eq_mul]
    congr 1
    rw [trace_single_one]
    have h := congr_fun (congr_fun hpt i) j
    simpa [partialTraceRight_apply, choiMatrix_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.one_apply] using h

/-- **Choi's theorem**: a linear map `𝒩` is completely positive iff its Choi matrix `𝒥_𝒩` is
positive semidefinite (`main.tex:561`, `main.tex:873`, `main.tex:994`). -/
theorem isCompletelyPositive_iff_choiMatrix_posSemidef [Finite ιA] [DecidableEq ιA] [Finite ιB]
    (N : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :
    IsCompletelyPositive N ↔ (choiMatrix N).PosSemidef := by
  classical
  have : Fintype ιA := Fintype.ofFinite ιA
  have : Fintype ιB := Fintype.ofFinite ιB
  constructor
  · intro hCP
    let v : ιA × ιA → ℂ := fun p => if p.1 = p.2 then 1 else 0
    have hv : (vecMulVec v (star v)).PosSemidef := posSemidef_vecMulVec_self_star v
    have hmap : (tensorIdMap ιA N (vecMulVec v (star v))).PosSemidef :=
      hCP.map_posSemidef_tensor hv
    convert hmap using 1
    ext ⟨i, k⟩ ⟨j, l⟩
    have hblock : (Matrix.of fun a b => vecMulVec v (star v) (i, a) (j, b)) =
        Matrix.single i j (1 : ℂ) := by
      ext a b
      simp only [Matrix.of_apply, vecMulVec_apply, Pi.star_apply, v, Matrix.single_apply]
      by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb]
    simp [tensorIdMap_apply, hblock, choiMatrix_apply]
  · intro hJ k ρ hρ
    let hH := hJ.isHermitian
    let lam := hH.eigenvalues
    let U : Matrix (ιA × ιB) (ιA × ιB) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
    let K : (ιA × ιB) → Matrix ιB ιA ℂ := fun a l i =>
      ((Real.sqrt (lam a) : ℝ) : ℂ) * U (i, l) a
    have hJ_eq (i j : ιA) (l m : ιB) :
        choiMatrix N (i, l) (j, m) = ∑ a, K a l i * star (K a m j) := by
      have hspec := congr_fun (congr_fun hH.spectral_theorem (i, l)) (j, m)
      simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        Matrix.mul_apply, diagonal_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        mul_ite, mul_zero, conjTranspose_apply] at hspec
      rw [hspec]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner :
          (∑ x : ιA × ιB, if x = a then (hH.eigenvectorUnitary : Matrix _ _ ℂ) (i, l) x *
            (hH.eigenvalues x : ℂ) else 0) = U (i, l) a * (lam a : ℂ) := by
        rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
        simp [U, lam]
      rw [hinner]
      simp only [K, star_mul', Complex.star_def, Complex.conj_ofReal, U]
      have hsq : (((Real.sqrt (lam a) : ℝ) : ℂ) * ((Real.sqrt (lam a) : ℝ) : ℂ)) =
          ((lam a : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hJ.eigenvalues_nonneg a)]
      calc U (i, l) a * (lam a : ℂ) * (starRingEnd ℂ) (U (j, m) a)
          = U (i, l) a * (((Real.sqrt (lam a) : ℝ) : ℂ) * ((Real.sqrt (lam a) : ℝ) : ℂ)) *
              (starRingEnd ℂ) (U (j, m) a) := by rw [hsq]
        _ = _ := by ring
    have hkraus : tensorIdMap (Fin k) N ρ =
        ∑ a, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K a) * ρ *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K a)ᴴ := by
      ext ⟨r, l⟩ ⟨r', m⟩
      rw [tensorIdMap_apply]
      have hN : N (Matrix.of fun i j => ρ (r, i) (r', j)) l m =
          ∑ i, ∑ j, ρ (r, i) (r', j) * choiMatrix N (i, l) (j, m) := by
        calc N (Matrix.of fun i j => ρ (r, i) (r', j)) l m
            = ofChoiMatrix (choiMatrix N) (Matrix.of fun i j => ρ (r, i) (r', j)) l m := by
                rw [ofChoiMatrix_choiMatrix]
          _ = ∑ i, ∑ j, ρ (r, i) (r', j) * choiMatrix N (i, l) (j, m) := by
                rw [ofChoiMatrix_apply]
                rfl
      rw [hN]
      have hrhs (a : ιA × ιB) :
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K a) * ρ *
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K a)ᴴ) (r, l) (r', m) =
          ∑ i : ιA, ∑ j : ιA, ρ (r, i) (r', j) * (K a l i * star (K a m j)) := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
          conjTranspose_kronecker, conjTranspose_one, Matrix.one_apply, conjTranspose_apply,
          ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
        rw [Finset.sum_eq_single r' (fun c _ hc => by
          exact Finset.sum_eq_zero fun j _ => by simp [hc]) (by simp)]
        trans ∑ j : ιA, (∑ i : ιA, K a l i * ρ (r, i) (r', j)) * (starRingEnd ℂ) (K a m j)
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single r (fun d _ hd => by
            exact Finset.sum_eq_zero fun i _ => by simp [Ne.symm hd]) (by simp)]
          simp
        · simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            simp only [Complex.star_def]; ring
      simp only [Matrix.sum_apply, hrhs]
      simp_rw [hJ_eq, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_comm.symm
    rw [hkraus]
    exact posSemidef_sum Finset.univ fun a _ => hρ.mul_mul_conjTranspose_same _

/-! ### Positive semidefiniteness via pure states and polarization -/

/-- Trace pairing of a matrix with a pure state `|ψ⟩⟨ψ|`:
`Tr[X |ψ⟩⟨ψ|] = ⟨ψ| X |ψ⟩`. -/
theorem trace_mul_pureState [Fintype ιA] (X : Matrix ιA ιA ℂ) (ψ : EuclideanSpace ℂ ιA) :
    (X * pureState ψ).trace = star ψ.ofLp ⬝ᵥ (X *ᵥ ψ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, dotProduct,
    mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Over `ℂ`, if `⟨v| X |v⟩` is real for every vector `v`, then `X` is Hermitian
(complex polarization identity). -/
theorem isHermitian_of_forall_dotProduct_im_eq_zero [Fintype ιA]
    {X : Matrix ιA ιA ℂ} (h : ∀ v : ιA → ℂ, (star v ⬝ᵥ (X *ᵥ v)).im = 0) :
    X.IsHermitian := by
  classical
  ext i j
  rw [conjTranspose_apply]
  let e : ιA → (ιA → ℂ) := fun a b => if b = a then 1 else 0
  have hquad (a b : ιA) (c : ℂ) :
      star (e a + c • e b) ⬝ᵥ (X *ᵥ (e a + c • e b)) =
        X a a + c * X a b + star c * X b a + (star c * c) * X b b := by
    have he (x y : ιA) : star (e x) ⬝ᵥ (X *ᵥ e y) = X x y := by
      simp [dotProduct, mulVec, e]
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, he]
    ring
  have hii : (X i i).im = 0 := by
    have := h (e i)
    simpa [dotProduct, mulVec, e] using this
  have hjj : (X j j).im = 0 := by
    have := h (e j)
    simpa [dotProduct, mulVec, e] using this
  have h1 := h (e i + (1 : ℂ) • e j)
  rw [hquad i j 1] at h1
  simp only [one_mul, star_one, Complex.add_im, hii, hjj, add_zero, zero_add] at h1
  have hI := h (e i + Complex.I • e j)
  rw [hquad i j Complex.I] at hI
  simp only [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_mul,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    Complex.neg_im, hii, hjj, add_zero, zero_add] at hI
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]; linarith
  · simp only [Complex.star_def, Complex.conj_im]; linarith

/-- A complex matrix `X` is positive semidefinite iff `Tr[X |ψ⟩⟨ψ|] ≥ 0` (in `ComplexOrder`)
for every unit vector `ψ` (`main.tex:654-656`). -/
theorem posSemidef_iff_forall_unit_pureState [Fintype ιA]
    (X : Matrix ιA ιA ℂ) :
    X.PosSemidef ↔ ∀ ψ : EuclideanSpace ℂ ιA, ‖ψ‖ = 1 → 0 ≤ (X * pureState ψ).trace := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hX ψ _
    rw [trace_mul_pureState]
    exact hX.2 ψ.ofLp
  · intro h
    have hall : ∀ v : ιA → ℂ, 0 ≤ star v ⬝ᵥ (X *ᵥ v) := by
      intro v
      let w : EuclideanSpace ℂ ιA := WithLp.toLp 2 v
      by_cases hw : ‖w‖ = 0
      · have hv0 : v = 0 := by
          have := norm_eq_zero.mp hw
          exact congrArg WithLp.ofLp this
        subst hv0; simp
      · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
        let ψ : EuclideanSpace ℂ ιA := ((‖w‖⁻¹ : ℝ) : ℂ) • w
        have hψ : ‖ψ‖ = 1 := by
          simp [ψ, norm_smul, inv_mul_cancel₀ (ne_of_gt hpos)]
        have htr := h ψ hψ
        rw [trace_mul_pureState] at htr
        have hscale : star v ⬝ᵥ (X *ᵥ v) =
            ((‖w‖ ^ 2 : ℝ) : ℂ) * (star ψ.ofLp ⬝ᵥ (X *ᵥ ψ.ofLp)) := by
          have hv : v = (‖w‖ : ℂ) • ψ.ofLp := by
            ext a
            simp only [ψ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, w]
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hpos),
              Complex.ofReal_one, one_mul]
          conv_lhs => rw [hv]
          simp only [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        rw [hscale]
        exact mul_nonneg (Complex.zero_le_real.mpr (sq_nonneg _)) htr
    have hH : X.IsHermitian :=
      isHermitian_of_forall_dotProduct_im_eq_zero fun v => ((Complex.le_def.mp (hall v)).2).symm
    exact ⟨hH, hall⟩

/-! ### Completely depolarizing channel and Kronecker PSD helper -/

/-- The Kronecker product of two positive semidefinite complex matrices is positive semidefinite. -/
theorem posSemidef_kronecker {A : Matrix ιA ιA ℂ} {B : Matrix ιB ιB ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  have h1 : (A.submatrix (Prod.fst (α := ιA) (β := ιB)) Prod.fst).PosSemidef :=
    hA.submatrix Prod.fst
  have h2 : (B.submatrix (Prod.snd (α := ιA) (β := ιB)) Prod.snd).PosSemidef :=
    hB.submatrix Prod.snd
  let K : Fin 2 → (ιA × ιB) → (ιA × ιB) → ℂ := fun i =>
    if i = 0 then (A.submatrix Prod.fst Prod.fst) else (B.submatrix Prod.snd Prod.snd)
  have hprod := TauCeti.posSemidef_schur_finset_prod (s := Finset.univ) (K := K) (by
    intro i _
    fin_cases i
    · simpa [K] using h1
    · simpa [K] using h2)
  have heq : A ⊗ₖ B = Matrix.of fun a b => ∏ i, K i a b := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [K, Fin.prod_univ_two, kroneckerMap_apply]
  rw [heq]
  exact hprod

/-- The completely depolarizing channel `𝒟(X) = Tr(X) • (|ιB|⁻¹ • I_B)`. -/
noncomputable def depolarizingMap (ιA ιB : Type*) [Fintype ιA] [Fintype ιB] [DecidableEq ιB] :
    Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ where
  toFun X := (X.trace * (Fintype.card ιB : ℂ)⁻¹) • (1 : Matrix ιB ιB ℂ)
  map_add' X Y := by rw [trace_add, add_mul, add_smul]
  map_smul' c X := by rw [trace_smul, smul_eq_mul, mul_assoc, smul_smul, RingHom.id_apply]

/-- Application formula for `depolarizingMap`. -/
theorem depolarizingMap_apply [Fintype ιA] [Fintype ιB] [DecidableEq ιB] (X : Matrix ιA ιA ℂ) :
    depolarizingMap ιA ιB X = (X.trace * (Fintype.card ιB : ℂ)⁻¹) • (1 : Matrix ιB ιB ℂ) := by
  rfl

/-- The Choi matrix of the completely depolarizing channel is `|ιB|⁻¹ • I`. -/
theorem choiMatrix_depolarizingMap [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] :
    choiMatrix (depolarizingMap ιA ιB) =
      ((Fintype.card ιB : ℂ)⁻¹) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [choiMatrix_apply, depolarizingMap_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Prod.mk.injEq, trace_single_one]
  by_cases hij : i = j
  · by_cases hkl : k = l <;> simp [hij, hkl]
  · simp [hij]

/-- The completely depolarizing channel is CPTP. -/
theorem isCPTP_depolarizingMap [Fintype ιA] [Fintype ιB] [DecidableEq ιB] [Nonempty ιB] :
    IsCPTP (depolarizingMap ιA ιB) := by
  classical
  constructor
  · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_depolarizingMap]
    have hc : (0 : ℂ) ≤ ((((Fintype.card ιB : ℝ)⁻¹ : ℝ)) : ℂ) :=
      Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using Matrix.PosSemidef.one.smul hc
  · intro X
    simp only [depolarizingMap_apply, trace_smul, trace_one, smul_eq_mul]
    have hB : (Fintype.card ιB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_assoc, inv_mul_cancel₀ hB, mul_one]

end Papers.arxiv_2405_17356
