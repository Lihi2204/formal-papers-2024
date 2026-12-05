module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqi Zhao, Andrew C. Doherty, Isaac H.
   Kim, "On the energy barrier of hypergraph product codes", arXiv:2407.20526v1,
   https://arxiv.org/abs/2407.20526v1, DOI: https://doi.org/10.1103/PhysRevLett.134.180601.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.DistanceBounds
public import PaperLib.InformationTheory.Coding.CSSCode.HypergraphProduct
public import Papers.arxiv_2407_20526.StabilizerBarrier

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.InformationTheory.Coding.InformationSet
import TauCeti.InformationTheory.Hamming

/-!
# Hypergraph Product CSS Codes, Vector Reshaping, Symmetries, and Canonical Logicals

This module builds the Tillich–Zémor hypergraph product CSS code matching Eq. (8)–(9)
(`\label{eq:parity_check_matrix}`) of `arXiv:2407.20526` directly on top of
`QuantumCoding.CSSCode.hgpCode` (via `.symm`), proves
its sparsity parameters, formalizes vector reshaping (Appendix A, `main.tex:257-273`),
establishes exact `X`/`Z` and sector-transpose symmetries, and proves completeness and
uniqueness of canonical logical operators (`main.tex:157-164`) together with the exact logical
dimension formula `k = k₁ k₂ + k₁ᵀ k₂ᵀ`.

## Main definitions

* `Papers.«arxiv-2407.20526».hgpCSSCode`, `Papers.«arxiv-2407.20526».hgpGenerators`: the
  hypergraph product CSS code `H_X = (H₁ ⊗ I_{n₂} | I_{r₁} ⊗ H₂ᵀ)`,
  `H_Z = (I_{n₁} ⊗ H₂ | H₁ᵀ ⊗ I_{r₂})` and its generator presentation.
* `Papers.«arxiv-2407.20526».reshapeVec`, `Papers.«arxiv-2407.20526».unreshapeMat`,
  `Papers.«arxiv-2407.20526».hammingNormMatrix`, `Papers.«arxiv-2407.20526».sectorOne`,
  `Papers.«arxiv-2407.20526».sectorTwo`, `Papers.«arxiv-2407.20526».ofSectors`: vector-matrix
  reshaping and qubit sector projections.
* `Papers.«arxiv-2407.20526».IsComplementCoordSet`, `Papers.«arxiv-2407.20526».IsCanonicalZ`,
  `Papers.«arxiv-2407.20526».IsElementaryCanonicalZ`: canonical and elementary canonical
  logical-`Z` operators.

## Main results

* `Papers.«arxiv-2407.20526».isSparseCSS_hgpCSSCode`,
  `Papers.«arxiv-2407.20526».isSparseGenerators_hgpGenerators`: HGP sparsity bounds.
* `Papers.«arxiv-2407.20526».reshapeVec_kronecker_mulVec`,
  `Papers.«arxiv-2407.20526».pauliEnergy_hgp_pauliZ`,
  `Papers.«arxiv-2407.20526».mem_hgp_hZ_generatedBy_iff`: Appendix A reshaping identities.
* `Papers.«arxiv-2407.20526».pauliEnergyBarrier_hgp_swap12`,
  `Papers.«arxiv-2407.20526».pauliEnergyBarrier_hgp_transposeSwap`: exact HGP symmetries.
* `Papers.«arxiv-2407.20526».exists_isComplementCoordSet`,
  `Papers.«arxiv-2407.20526».exists_unique_canonicalZ_equiv`,
  `Papers.«arxiv-2407.20526».isCanonicalZ_iff_basis_expansion`,
  `Papers.«arxiv-2407.20526».hgp_numLogicalQubits_eq`: completeness, uniqueness, basis form,
  and dimension of canonical logical-`Z` operators.
-/

public section

namespace Papers.arxiv_2407_20526

open Finset Matrix
open InformationTheory.Coding
open scoped BigOperators

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide

/-! ### 1. Hypergraph product CSS code and sparsity parameters -/

section HGPDef

variable {V₁ C₁ V₂ C₂ : Type*}
  [Fintype V₁] [Fintype C₁] [Fintype V₂] [Fintype C₂]
  [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂] [DecidableEq C₂]

/-- The hypergraph product CSS code of binary parity-check matrices `H₁ : Matrix C₁ V₁ (ZMod 2)`
and `H₂ : Matrix C₂ V₂ (ZMod 2)` in the convention of `arXiv:2407.20526`
(`\label{eq:parity_check_matrix}`): `H_X = (H₁ ⊗ I_{V₂} | I_{C₁} ⊗ H₂ᵀ)` and
`H_Z = (I_{V₁} ⊗ H₂ | H₁ᵀ ⊗ I_{C₂})`, constructed from `QuantumCoding.CSSCode.hgpHZ` and
`QuantumCoding.CSSCode.hgpHX`. -/
def hgpCSSCode (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    CSSCode (C₁ × V₂) (V₁ × C₂) ((V₁ × V₂) ⊕ (C₁ × C₂)) where
  hX := QuantumCoding.CSSCode.hgpHZ H₁ H₂
  hZ := QuantumCoding.CSSCode.hgpHX H₁ H₂
  orth := by
    have h : QuantumCoding.CSSCode.hgpHX H₁ H₂ * (QuantumCoding.CSSCode.hgpHZ H₁ H₂)ᵀ = 0 :=
      QuantumCoding.CSSCode.hgpCode_commutes H₁ H₂
    rw [← Matrix.transpose_transpose (QuantumCoding.CSSCode.hgpHZ H₁ H₂),
      ← Matrix.transpose_mul, h, Matrix.transpose_zero]

/-- The `X`-check matrix of `hgpCSSCode H₁ H₂` is `QuantumCoding.CSSCode.hgpHZ H₁ H₂`. -/
@[simp]
theorem hgpCSSCode_hX (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    (hgpCSSCode H₁ H₂).hX = QuantumCoding.CSSCode.hgpHZ H₁ H₂ := by
  rfl

/-- The `Z`-check matrix of `hgpCSSCode H₁ H₂` is `QuantumCoding.CSSCode.hgpHX H₁ H₂`. -/
@[simp]
theorem hgpCSSCode_hZ (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    (hgpCSSCode H₁ H₂).hZ = QuantumCoding.CSSCode.hgpHX H₁ H₂ := by
  rfl

/-- Canonical stabilizer generator presentation of `hgpCSSCode H₁ H₂`. -/
noncomputable def hgpGenerators (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    StabilizerGenerators ((C₁ × V₂) ⊕ (V₁ × C₂)) ((V₁ × V₂) ⊕ (C₁ × C₂)) :=
  cssStabilizerGenerators (hgpCSSCode H₁ H₂)

/-- Equation lemma exposing `hgpGenerators` as `cssStabilizerGenerators (hgpCSSCode H₁ H₂)`. -/
theorem hgpGenerators_eq (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    hgpGenerators H₁ H₂ = cssStabilizerGenerators (hgpCSSCode H₁ H₂) := by
  rfl

/-- Matrix sparsity of `hgpCSSCode H₁ H₂` derived from row and column weight bounds on
`H₁` and `H₂`. -/
theorem isSparseCSS_hgpCSSCode {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)}
    {d₁r d₁c d₂r d₂c : ℕ}
    (h₁r : ∀ c₁, hammingNorm (H₁.row c₁) ≤ d₁r) (h₁c : ∀ v₁, hammingNorm (H₁.col v₁) ≤ d₁c)
    (h₂r : ∀ c₂, hammingNorm (H₂.row c₂) ≤ d₂r) (h₂c : ∀ v₂, hammingNorm (H₂.col v₂) ≤ d₂c) :
    IsSparseCSS (hgpCSSCode H₁ H₂)
      (max (d₁r + d₂c) (d₂r + d₁c)) (max (max d₁r d₁c) (max d₂r d₂c)) := by
  rw [isSparseCSS_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨c₁, v₂⟩
    have hw : hammingNorm ((hgpCSSCode H₁ H₂).hX.row (c₁, v₂)) =
        hammingNorm (H₁.row c₁) + hammingNorm (H₂.col v₂) := by
      simpa [hgpCSSCode_hX, QuantumCoding.CSSCode.zCheckWeight_eq_hammingNorm] using
        QuantumCoding.CSSCode.hgpCode_zCheckWeight H₁ H₂ c₁ v₂
    rw [hw]
    exact (Nat.add_le_add (h₁r c₁) (h₂c v₂)).trans (le_max_left _ _)
  · rintro ⟨v₁, c₂⟩
    have hw : hammingNorm ((hgpCSSCode H₁ H₂).hZ.row (v₁, c₂)) =
        hammingNorm (H₂.row c₂) + hammingNorm (H₁.col v₁) := by
      simpa [hgpCSSCode_hZ, QuantumCoding.CSSCode.xCheckWeight_eq_hammingNorm] using
        QuantumCoding.CSSCode.hgpCode_xCheckWeight H₁ H₂ v₁ c₂
    rw [hw]
    exact (Nat.add_le_add (h₂r c₂) (h₁c v₁)).trans (le_max_right _ _)
  · rintro (⟨v₁, v₂⟩ | ⟨c₁, c₂⟩)
    · have hd : hammingNorm ((hgpCSSCode H₁ H₂).hX.col (.inl (v₁, v₂))) =
          hammingNorm (H₁.col v₁) := by
        simpa [hgpCSSCode_hX, QuantumCoding.CSSCode.zCheckDegree_eq_hammingNorm] using
          QuantumCoding.CSSCode.hgpCode_zCheckDegree_inl H₁ H₂ v₁ v₂
      rw [hd]
      exact (h₁c v₁).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hd : hammingNorm ((hgpCSSCode H₁ H₂).hX.col (.inr (c₁, c₂))) =
          hammingNorm (H₂.row c₂) := by
        simpa [hgpCSSCode_hX, QuantumCoding.CSSCode.zCheckDegree_eq_hammingNorm] using
          QuantumCoding.CSSCode.hgpCode_zCheckDegree_inr H₁ H₂ c₁ c₂
      rw [hd]
      exact (h₂r c₂).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rintro (⟨v₁, v₂⟩ | ⟨c₁, c₂⟩)
    · have hd : hammingNorm ((hgpCSSCode H₁ H₂).hZ.col (.inl (v₁, v₂))) =
          hammingNorm (H₂.col v₂) := by
        simpa [hgpCSSCode_hZ, QuantumCoding.CSSCode.xCheckDegree_eq_hammingNorm] using
          QuantumCoding.CSSCode.hgpCode_xCheckDegree_inl H₁ H₂ v₁ v₂
      rw [hd]
      exact (h₂c v₂).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hd : hammingNorm ((hgpCSSCode H₁ H₂).hZ.col (.inr (c₁, c₂))) =
          hammingNorm (H₁.row c₁) := by
        simpa [hgpCSSCode_hZ, QuantumCoding.CSSCode.xCheckDegree_eq_hammingNorm] using
          QuantumCoding.CSSCode.hgpCode_xCheckDegree_inr H₁ H₂ c₁ c₂
      rw [hd]
      exact (h₁r c₁).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Total-degree sparsity of `hgpGenerators H₁ H₂` derived from row and column weight bounds on
`H₁` and `H₂`. -/
theorem isSparseGenerators_hgpGenerators {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)}
    {d₁r d₁c d₂r d₂c : ℕ}
    (h₁r : ∀ c₁, hammingNorm (H₁.row c₁) ≤ d₁r) (h₁c : ∀ v₁, hammingNorm (H₁.col v₁) ≤ d₁c)
    (h₂r : ∀ c₂, hammingNorm (H₂.row c₂) ≤ d₂r) (h₂c : ∀ v₂, hammingNorm (H₂.col v₂) ≤ d₂c) :
    IsSparseGenerators (hgpGenerators H₁ H₂)
      (max (d₁r + d₂c) (d₂r + d₁c)) (max (d₁c + d₂c) (d₁r + d₂r)) := by
  have hcss := (isSparseCSS_iff _ _ _).mp (isSparseCSS_hgpCSSCode h₁r h₁c h₂r h₂c)
  rw [isSparseGenerators_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨c₁, v₂⟩ | ⟨v₁, c₂⟩)
    · simpa [hgpGenerators, Matrix.row] using hcss.1 (c₁, v₂)
    · simpa [hgpGenerators, Matrix.row] using hcss.2.1 (v₁, c₂)
  · intro q
    classical
    have hcard :
        #(Finset.univ.filter fun r : (C₁ × V₂) ⊕ (V₁ × C₂) ↦
            q ∈ ((hgpGenerators H₁ H₂).gen r).support) =
          hammingNorm ((hgpCSSCode H₁ H₂).hX.col q) +
            hammingNorm ((hgpCSSCode H₁ H₂).hZ.col q) := by
      have hsplit :
          (Finset.univ.filter fun r : (C₁ × V₂) ⊕ (V₁ × C₂) ↦
              q ∈ ((hgpGenerators H₁ H₂).gen r).support) =
            (Finset.univ.filter fun i : C₁ × V₂ ↦ (hgpCSSCode H₁ H₂).hX i q ≠ 0).disjSum
              (Finset.univ.filter fun j : V₁ × C₂ ↦ (hgpCSSCode H₁ H₂).hZ j q ≠ 0) := by
        ext (i | j)
        · simp [hgpGenerators, PauliOp.mem_support_iff]
        · simp [hgpGenerators, PauliOp.mem_support_iff]
      rw [hsplit, Finset.card_disjSum, hammingNorm, hammingNorm]
      rfl
    rw [hcard]
    rcases q with ⟨v₁, v₂⟩ | ⟨c₁, c₂⟩
    · have hx : hammingNorm ((hgpCSSCode H₁ H₂).hX.col (.inl (v₁, v₂))) =
          hammingNorm (H₁.col v₁) := by
        simpa [hgpCSSCode_hX, QuantumCoding.CSSCode.zCheckDegree_eq_hammingNorm] using
          QuantumCoding.CSSCode.hgpCode_zCheckDegree_inl H₁ H₂ v₁ v₂
      have hz : hammingNorm ((hgpCSSCode H₁ H₂).hZ.col (.inl (v₁, v₂))) =
          hammingNorm (H₂.col v₂) := by
        simpa [hgpCSSCode_hZ, QuantumCoding.CSSCode.xCheckDegree_eq_hammingNorm] using
          QuantumCoding.CSSCode.hgpCode_xCheckDegree_inl H₁ H₂ v₁ v₂
      rw [hx, hz]
      exact (Nat.add_le_add (h₁c v₁) (h₂c v₂)).trans (le_max_left _ _)
    · have hx : hammingNorm ((hgpCSSCode H₁ H₂).hX.col (.inr (c₁, c₂))) =
          hammingNorm (H₂.row c₂) := by
        simpa [hgpCSSCode_hX, QuantumCoding.CSSCode.zCheckDegree_eq_hammingNorm] using
          QuantumCoding.CSSCode.hgpCode_zCheckDegree_inr H₁ H₂ c₁ c₂
      have hz : hammingNorm ((hgpCSSCode H₁ H₂).hZ.col (.inr (c₁, c₂))) =
          hammingNorm (H₁.row c₁) := by
        simpa [hgpCSSCode_hZ, QuantumCoding.CSSCode.xCheckDegree_eq_hammingNorm] using
          QuantumCoding.CSSCode.hgpCode_xCheckDegree_inr H₁ H₂ c₁ c₂
      rw [hx, hz, add_comm]
      exact (Nat.add_le_add (h₁r c₁) (h₂r c₂)).trans (le_max_right _ _)

end HGPDef

/-! ### 2. Vector reshaping (Appendix A) and sector matrix representation -/

section Reshaping

variable {α β γ δ : Type*}

/-- Reshape a product-indexed vector `v : α × β → ZMod 2` into an `α × β` matrix
(Appendix A, `main.tex:257-273`). -/
def reshapeVec (v : α × β → ZMod 2) : Matrix α β (ZMod 2) :=
  Matrix.of fun i j ↦ v (i, j)

/-- Flatten an `α × β` matrix into a product-indexed vector `α × β → ZMod 2`. -/
def unreshapeMat (M : Matrix α β (ZMod 2)) : α × β → ZMod 2 :=
  fun p ↦ M p.1 p.2

/-- Entrywise evaluation of `reshapeVec`. -/
@[simp]
theorem reshapeVec_apply (v : α × β → ZMod 2) (i : α) (j : β) :
    reshapeVec v i j = v (i, j) := by
  rfl

/-- Evaluation of `unreshapeMat`. -/
@[simp]
theorem unreshapeMat_apply (M : Matrix α β (ZMod 2)) (p : α × β) :
    unreshapeMat M p = M p.1 p.2 := by
  rfl

/-- `reshapeVec (unreshapeMat M) = M`. -/
@[simp]
theorem reshapeVec_unreshapeMat (M : Matrix α β (ZMod 2)) :
    reshapeVec (unreshapeMat M) = M := by
  ext i j; rfl

/-- `unreshapeMat (reshapeVec v) = v`. -/
@[simp]
theorem unreshapeMat_reshapeVec (v : α × β → ZMod 2) :
    unreshapeMat (reshapeVec v) = v := by
  ext ⟨i, j⟩; rfl

/-- Hamming weight `wt(M)` of a binary matrix `M : Matrix α β (ZMod 2)`. -/
def hammingNormMatrix [Fintype α] [Fintype β] (M : Matrix α β (ZMod 2)) : ℕ :=
  hammingNorm (unreshapeMat M)

/-- `hammingNormMatrix M` equals the sum of row Hamming weights `∑ i, hammingNorm (M.row i)`. -/
theorem hammingNormMatrix_eq_sum_rows [Fintype α] [Fintype β] (M : Matrix α β (ZMod 2)) :
    hammingNormMatrix M = ∑ i : α, hammingNorm (M.row i) := by
  rw [hammingNormMatrix, hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hammingNorm, Finset.card_filter]
  rfl

/-- `hammingNormMatrix` is invariant under matrix transpose. -/
@[simp]
theorem hammingNormMatrix_transpose [Fintype α] [Fintype β] (M : Matrix α β (ZMod 2)) :
    hammingNormMatrix Mᵀ = hammingNormMatrix M := by
  rw [hammingNormMatrix, hammingNormMatrix]
  exact Equiv.hammingNorm_comp (Equiv.prodComm β α) (unreshapeMat M)

/-- **Appendix A reshaping identity** (`main.tex:269`): `(A ⊗ B) v` reshapes to `A * V * Bᵀ`. -/
theorem reshapeVec_kronecker_mulVec [Fintype α] [Fintype β]
    (A : Matrix γ α (ZMod 2)) (B : Matrix δ β (ZMod 2)) (v : α × β → ZMod 2) :
    reshapeVec (Matrix.kroneckerMap (· * ·) A B *ᵥ v) = A * reshapeVec v * Bᵀ := by
  ext c d
  simp only [reshapeVec_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Appendix A weight identity** (`main.tex:272`): `wt((A ⊗ B) v) = wt(A V Bᵀ)`. -/
theorem hammingNorm_kronecker_mulVec [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (A : Matrix γ α (ZMod 2)) (B : Matrix δ β (ZMod 2)) (v : α × β → ZMod 2) :
    hammingNorm (Matrix.kroneckerMap (· * ·) A B *ᵥ v) =
      hammingNormMatrix (A * reshapeVec v * Bᵀ) := by
  rw [← reshapeVec_kronecker_mulVec, hammingNormMatrix, unreshapeMat_reshapeVec]

/-- Rank-1 matrix supported on column `α₀` with column entries `x : α → ZMod 2`. -/
def colMatrix [DecidableEq β] (x : α → ZMod 2) (α₀ : β) : Matrix α β (ZMod 2) :=
  Matrix.of fun i j ↦ if j = α₀ then x i else 0

/-- Entrywise evaluation of `colMatrix`. -/
@[simp]
theorem colMatrix_apply [DecidableEq β] (x : α → ZMod 2) (α₀ : β) (i : α) (j : β) :
    colMatrix x α₀ i j = if j = α₀ then x i else 0 := by
  rfl

/-- Rank-1 matrix supported on row `β₀` with row entries `b : β → ZMod 2`. -/
def rowMatrix [DecidableEq α] (β₀ : α) (b : β → ZMod 2) : Matrix α β (ZMod 2) :=
  Matrix.of fun i j ↦ if i = β₀ then b j else 0

/-- Entrywise evaluation of `rowMatrix`. -/
@[simp]
theorem rowMatrix_apply [DecidableEq α] (β₀ : α) (b : β → ZMod 2) (i : α) (j : β) :
    rowMatrix β₀ b i j = if i = β₀ then b j else 0 := by
  rfl

/-- Transpose of `colMatrix x α₀` is `rowMatrix α₀ x`. -/
@[simp]
theorem transpose_colMatrix [DecidableEq β] (x : α → ZMod 2) (α₀ : β) :
    (colMatrix x α₀)ᵀ = rowMatrix α₀ x := by
  ext j i; simp

/-- Transpose of `rowMatrix β₀ b` is `colMatrix b β₀`. -/
@[simp]
theorem transpose_rowMatrix [DecidableEq α] (β₀ : α) (b : β → ZMod 2) :
    (rowMatrix β₀ b)ᵀ = colMatrix b β₀ := by
  ext j i; simp

/-- Left-multiplying `colMatrix x α₀` by `H` yields `colMatrix (H *ᵥ x) α₀`. -/
theorem mul_colMatrix [Fintype α] [DecidableEq β]
    (H : Matrix γ α (ZMod 2)) (x : α → ZMod 2) (α₀ : β) :
    H * colMatrix x α₀ = colMatrix (H *ᵥ x) α₀ := by
  ext c j
  simp only [Matrix.mul_apply, colMatrix_apply, Matrix.mulVec, dotProduct]
  by_cases hj : j = α₀ <;> simp [hj]

/-- Hamming weight of `colMatrix x α₀` equals `hammingNorm x`. -/
@[simp]
theorem hammingNormMatrix_colMatrix [Fintype α] [Fintype β] [DecidableEq β]
    (x : α → ZMod 2) (α₀ : β) :
    hammingNormMatrix (colMatrix x α₀) = hammingNorm x := by
  rw [hammingNormMatrix_eq_sum_rows, hammingNorm]
  simp only [hammingNorm, Matrix.row_apply, colMatrix_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single α₀]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ α₀) h

end Reshaping

section SectorAlgebra

variable {V₁ C₁ V₂ C₂ : Type*}

/-- First-sector (`V₁ × V₂`) reshaped matrix of an HGP qubit vector. -/
def sectorOne (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) : Matrix V₁ V₂ (ZMod 2) :=
  Matrix.of fun v₁ v₂ ↦ z (.inl (v₁, v₂))

/-- Second-sector (`C₁ × C₂`) reshaped matrix of an HGP qubit vector. -/
def sectorTwo (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) : Matrix C₁ C₂ (ZMod 2) :=
  Matrix.of fun c₁ c₂ ↦ z (.inr (c₁, c₂))

/-- Assemble an HGP qubit vector from its two sector matrices `(Z₁, Z₂)`. -/
def ofSectors (Z₁ : Matrix V₁ V₂ (ZMod 2)) (Z₂ : Matrix C₁ C₂ (ZMod 2)) :
    (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2 :=
  Sum.elim (unreshapeMat Z₁) (unreshapeMat Z₂)

@[simp]
theorem sectorOne_apply (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) (v₁ : V₁) (v₂ : V₂) :
    sectorOne z v₁ v₂ = z (.inl (v₁, v₂)) := by
  rfl

@[simp]
theorem sectorTwo_apply (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) (c₁ : C₁) (c₂ : C₂) :
    sectorTwo z c₁ c₂ = z (.inr (c₁, c₂)) := by
  rfl

@[simp]
theorem ofSectors_inl (Z₁ : Matrix V₁ V₂ (ZMod 2)) (Z₂ : Matrix C₁ C₂ (ZMod 2))
    (v₁ : V₁) (v₂ : V₂) :
    ofSectors Z₁ Z₂ (.inl (v₁, v₂)) = Z₁ v₁ v₂ := by
  rfl

@[simp]
theorem ofSectors_inr (Z₁ : Matrix V₁ V₂ (ZMod 2)) (Z₂ : Matrix C₁ C₂ (ZMod 2))
    (c₁ : C₁) (c₂ : C₂) :
    ofSectors Z₁ Z₂ (.inr (c₁, c₂)) = Z₂ c₁ c₂ := by
  rfl

@[simp]
theorem sectorOne_ofSectors (Z₁ : Matrix V₁ V₂ (ZMod 2)) (Z₂ : Matrix C₁ C₂ (ZMod 2)) :
    sectorOne (ofSectors Z₁ Z₂) = Z₁ := by
  ext v₁ v₂; rfl

@[simp]
theorem sectorTwo_ofSectors (Z₁ : Matrix V₁ V₂ (ZMod 2)) (Z₂ : Matrix C₁ C₂ (ZMod 2)) :
    sectorTwo (ofSectors Z₁ Z₂) = Z₂ := by
  ext c₁ c₂; rfl

@[simp]
theorem ofSectors_sectors (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) :
    ofSectors (sectorOne z) (sectorTwo z) = z := by
  ext (⟨v₁, v₂⟩ | ⟨c₁, c₂⟩) <;> rfl

@[simp]
theorem ofSectors_zero :
    ofSectors (0 : Matrix V₁ V₂ (ZMod 2)) (0 : Matrix C₁ C₂ (ZMod 2)) = 0 := by
  ext (⟨v₁, v₂⟩ | ⟨c₁, c₂⟩) <;> rfl

@[simp]
theorem ofSectors_add (Z₁ W₁ : Matrix V₁ V₂ (ZMod 2)) (Z₂ W₂ : Matrix C₁ C₂ (ZMod 2)) :
    ofSectors (Z₁ + W₁) (Z₂ + W₂) = ofSectors Z₁ Z₂ + ofSectors W₁ W₂ := by
  ext (⟨v₁, v₂⟩ | ⟨c₁, c₂⟩) <;> rfl

@[simp]
theorem sectorOne_zero :
    sectorOne (0 : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) = 0 := by
  ext v₁ v₂; rfl

@[simp]
theorem sectorTwo_zero :
    sectorTwo (0 : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) = 0 := by
  ext c₁ c₂; rfl

@[simp]
theorem sectorOne_add (z w : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) :
    sectorOne (z + w) = sectorOne z + sectorOne w := by
  ext v₁ v₂; rfl

@[simp]
theorem sectorTwo_add (z w : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) :
    sectorTwo (z + w) = sectorTwo z + sectorTwo w := by
  ext c₁ c₂; rfl

variable [Fintype V₁] [Fintype C₁] [Fintype V₂] [Fintype C₂]
  [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂] [DecidableEq C₂]

/-- Reshaped `X`-syndrome of an HGP `Z`-operator
(`\label{eq:energy_expression_hgp_reshape}`, `main.tex:283`):
`H_X *ᵥ ofSectors Z₁ Z₂` reshapes to `H₁ * Z₁ + Z₂ * H₂`. -/
theorem reshapeVec_hgpHX_mulVec (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (Z₁ : Matrix V₁ V₂ (ZMod 2)) (Z₂ : Matrix C₁ C₂ (ZMod 2)) :
    reshapeVec ((hgpCSSCode H₁ H₂).hX *ᵥ ofSectors Z₁ Z₂) = H₁ * Z₁ + Z₂ * H₂ := by
  ext c₁ v₂
  simp only [reshapeVec_apply, Matrix.mulVec, dotProduct, hgpCSSCode_hX,
    Fintype.sum_sum_type, Fintype.sum_prod_type, QuantumCoding.CSSCode.hgpHZ_apply_inl,
    QuantumCoding.CSSCode.hgpHZ_apply_inr, ofSectors_inl, ofSectors_inr, Matrix.add_apply,
    Matrix.mul_apply]
  congr 1
  · trans ∑ v₁ : V₁, ∑ v₂' : V₂, (if v₂ = v₂' then H₁ c₁ v₁ else 0) * Z₁ v₁ v₂'
    · rfl
    · refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [Finset.sum_eq_single v₂]
      · simp
      · intro v₂' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ v₂) h
  · rw [Finset.sum_eq_single c₁]
    · refine Finset.sum_congr rfl fun c₂ _ ↦ by simp [mul_comm]
    · intro c₁' _ hne
      exact Finset.sum_eq_zero fun c₂ _ ↦ by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ c₁) h

/-- Reshaped energy formula (`\label{eq:energy_expression_hgp_reshape}`, `main.tex:283`):
energy of a pure `Z`-type Pauli operator `z` in the HGP code
equals `wt(H₁ * Z₁ + Z₂ * H₂)`. -/
theorem pauliEnergy_hgp_pauliZ (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) :
    pauliEnergy (hgpGenerators H₁ H₂) (PauliOp.pauliZ z) =
      hammingNormMatrix (H₁ * sectorOne z + sectorTwo z * H₂) := by
  rw [hgpGenerators, pauliEnergy_css_pauliZ]
  conv_lhs => rw [← ofSectors_sectors z]
  rw [← reshapeVec_hgpHX_mulVec H₁ H₂, hammingNormMatrix, unreshapeMat_reshapeVec]

/-- Reshaped `Z`-syndrome of an HGP `X`-operator:
`H_Z *ᵥ ofSectors X₁ X₂` reshapes to `(H₂ * X₁ᵀ + X₂ᵀ * H₁)ᵀ`. -/
theorem reshapeVec_hgpHZ_mulVec (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (X₁ : Matrix V₁ V₂ (ZMod 2)) (X₂ : Matrix C₁ C₂ (ZMod 2)) :
    reshapeVec ((hgpCSSCode H₁ H₂).hZ *ᵥ ofSectors X₁ X₂) = (H₂ * X₁ᵀ + X₂ᵀ * H₁)ᵀ := by
  ext v₁ c₂
  simp only [reshapeVec_apply, Matrix.mulVec, dotProduct, hgpCSSCode_hZ,
    Fintype.sum_sum_type, Fintype.sum_prod_type, QuantumCoding.CSSCode.hgpHX_apply_inl,
    QuantumCoding.CSSCode.hgpHX_apply_inr, ofSectors_inl, ofSectors_inr, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.mul_apply]
  congr 1
  · rw [Finset.sum_eq_single v₁]
    · refine Finset.sum_congr rfl fun v₂ _ ↦ by simp
    · intro v₁' _ hne
      exact Finset.sum_eq_zero fun v₂ _ ↦ by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ v₁) h
  · refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.sum_eq_single c₂]
    · simp [mul_comm]
    · intro c₂' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ c₂) h

/-- Characterization of `Z`-stabilizers in reshaped matrix form:
`ofSectors Z₁ Z₂ ∈ hZ.generatedBy` iff `∃ A : Matrix V₁ C₂ (ZMod 2), Z₁ = A * H₂ ∧ Z₂ = H₁ * A`. -/
theorem mem_hgp_hZ_generatedBy_iff (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (Z₁ : Matrix V₁ V₂ (ZMod 2)) (Z₂ : Matrix C₁ C₂ (ZMod 2)) :
    ofSectors Z₁ Z₂ ∈ (hgpCSSCode H₁ H₂).hZ.generatedBy ↔
      ∃ A : Matrix V₁ C₂ (ZMod 2), Z₁ = A * H₂ ∧ Z₂ = H₁ * A := by
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨reshapeVec a, ?_, ?_⟩
    · ext v₁ v₂
      have hval := congrFun ha (.inl (v₁, v₂))
      simp only [Matrix.vecMul, dotProduct, hgpCSSCode_hZ, Fintype.sum_prod_type,
        QuantumCoding.CSSCode.hgpHX_apply_inl, ofSectors_inl] at hval
      rw [← hval, Matrix.mul_apply]
      rw [Finset.sum_eq_single v₁]
      · refine Finset.sum_congr rfl fun c₂ _ ↦ by simp
      · intro v₁' _ hne
        exact Finset.sum_eq_zero fun c₂ _ ↦ by simp [hne]
      · intro h; exact absurd (Finset.mem_univ v₁) h
    · ext c₁ c₂
      have hval := congrFun ha (.inr (c₁, c₂))
      simp only [Matrix.vecMul, dotProduct, hgpCSSCode_hZ, Fintype.sum_prod_type,
        QuantumCoding.CSSCode.hgpHX_apply_inr, ofSectors_inr] at hval
      rw [← hval, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [Finset.sum_eq_single c₂]
      · simp [mul_comm]
      · intro c₂' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ c₂) h
  · rintro ⟨A, rfl, rfl⟩
    refine ⟨unreshapeMat A, ?_⟩
    ext (⟨v₁, v₂⟩ | ⟨c₁, c₂⟩)
    · simp only [Matrix.vecMul, dotProduct, hgpCSSCode_hZ, Fintype.sum_prod_type,
        QuantumCoding.CSSCode.hgpHX_apply_inl, unreshapeMat_apply, ofSectors_inl,
        Matrix.mul_apply]
      rw [Finset.sum_eq_single v₁]
      · refine Finset.sum_congr rfl fun c₂ _ ↦ by simp
      · intro v₁' _ hne
        exact Finset.sum_eq_zero fun c₂ _ ↦ by simp [hne]
      · intro h; exact absurd (Finset.mem_univ v₁) h
    · simp only [Matrix.vecMul, dotProduct, hgpCSSCode_hZ, Fintype.sum_prod_type,
        QuantumCoding.CSSCode.hgpHX_apply_inr, unreshapeMat_apply, ofSectors_inr,
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [Finset.sum_eq_single c₂]
      · simp [mul_comm]
      · intro c₂' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ c₂) h

end SectorAlgebra

/-! ### 3. Exact `X`/`Z` and sector-transpose symmetries of HGP codes -/

section HGPSymmetries

variable {V₁ C₁ V₂ C₂ : Type*}

/-- Qubit permutation swapping the two classical code factors:
`((V₁ × V₂) ⊕ (C₁ × C₂)) ≃ ((V₂ × V₁) ⊕ (C₂ × C₁))`. -/
def hgpSwapEquiv : ((V₁ × V₂) ⊕ (C₁ × C₂)) ≃ ((V₂ × V₁) ⊕ (C₂ × C₁)) :=
  Equiv.sumCongr (Equiv.prodComm V₁ V₂) (Equiv.prodComm C₁ C₂)

/-- Evaluation of `hgpSwapEquiv` on sector 1. -/
@[simp]
theorem hgpSwapEquiv_inl (v₁ : V₁) (v₂ : V₂) :
    hgpSwapEquiv (C₁ := C₁) (C₂ := C₂) (.inl (v₁, v₂)) = .inl (v₂, v₁) := by
  rfl

/-- Evaluation of `hgpSwapEquiv` on sector 2. -/
@[simp]
theorem hgpSwapEquiv_inr (c₁ : C₁) (c₂ : C₂) :
    hgpSwapEquiv (V₁ := V₁) (V₂ := V₂) (.inr (c₁, c₂)) = .inr (c₂, c₁) := by
  rfl

/-- Evaluation of `hgpSwapEquiv.symm` on sector 1. -/
@[simp]
theorem hgpSwapEquiv_symm_inl (v₂ : V₂) (v₁ : V₁) :
    (hgpSwapEquiv (V₁ := V₁) (C₁ := C₁) (V₂ := V₂) (C₂ := C₂)).symm (.inl (v₂, v₁)) =
      .inl (v₁, v₂) := by
  rfl

/-- Evaluation of `hgpSwapEquiv.symm` on sector 2. -/
@[simp]
theorem hgpSwapEquiv_symm_inr (c₂ : C₂) (c₁ : C₁) :
    (hgpSwapEquiv (V₁ := V₁) (C₁ := C₁) (V₂ := V₂) (C₂ := C₂)).symm (.inr (c₂, c₁)) =
      .inr (c₁, c₂) := by
  rfl

/-- Qubit permutation transposing sectors `(H₁, H₂) ↦ (H₂ᵀ, H₁ᵀ)`:
`((V₁ × V₂) ⊕ (C₁ × C₂)) ≃ ((C₂ × C₁) ⊕ (V₂ × V₁))`. -/
def hgpTransposeEquiv : ((V₁ × V₂) ⊕ (C₁ × C₂)) ≃ ((C₂ × C₁) ⊕ (V₂ × V₁)) :=
  (Equiv.sumComm (V₁ × V₂) (C₁ × C₂)).trans
    (Equiv.sumCongr (Equiv.prodComm C₁ C₂) (Equiv.prodComm V₁ V₂))

/-- Evaluation of `hgpTransposeEquiv` on sector 1. -/
@[simp]
theorem hgpTransposeEquiv_inl (v₁ : V₁) (v₂ : V₂) :
    hgpTransposeEquiv (C₁ := C₁) (C₂ := C₂) (.inl (v₁, v₂)) = .inr (v₂, v₁) := by
  rfl

/-- Evaluation of `hgpTransposeEquiv` on sector 2. -/
@[simp]
theorem hgpTransposeEquiv_inr (c₁ : C₁) (c₂ : C₂) :
    hgpTransposeEquiv (V₁ := V₁) (V₂ := V₂) (.inr (c₁, c₂)) = .inl (c₂, c₁) := by
  rfl

/-- Evaluation of `hgpTransposeEquiv.symm` on sector 1. -/
@[simp]
theorem hgpTransposeEquiv_symm_inl (c₂ : C₂) (c₁ : C₁) :
    (hgpTransposeEquiv (V₁ := V₁) (C₁ := C₁) (V₂ := V₂) (C₂ := C₂)).symm (.inl (c₂, c₁)) =
      .inr (c₁, c₂) := by
  rfl

/-- Evaluation of `hgpTransposeEquiv.symm` on sector 2. -/
@[simp]
theorem hgpTransposeEquiv_symm_inr (v₂ : V₂) (v₁ : V₁) :
    (hgpTransposeEquiv (V₁ := V₁) (C₁ := C₁) (V₂ := V₂) (C₂ := C₂)).symm (.inr (v₂, v₁)) =
      .inl (v₁, v₂) := by
  rfl

variable [Fintype V₁] [Fintype C₁] [Fintype V₂] [Fintype C₂]
  [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂] [DecidableEq C₂]

/-- `hgpCSSCode H₁ H₂`'s `Z`-check matrix is a coordinate reindexing of `hgpCSSCode H₂ H₁`'s
`X`-check matrix. -/
theorem hgpHZ_eq_submatrix_hgpHX_swap (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    (hgpCSSCode H₁ H₂).hZ =
      (hgpCSSCode H₂ H₁).hX.submatrix (Equiv.prodComm V₁ C₂) hgpSwapEquiv := by
  ext ⟨v₁, c₂⟩ (⟨v₁', v₂⟩ | ⟨c₁, c₂'⟩)
  · simp [hgpSwapEquiv]
  · simp [hgpSwapEquiv]

/-- `hgpCSSCode H₁ H₂`'s `X`-check matrix is a coordinate reindexing of `hgpCSSCode H₂ H₁`'s
`Z`-check matrix. -/
theorem hgpHX_eq_submatrix_hgpHZ_swap (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    (hgpCSSCode H₁ H₂).hX =
      (hgpCSSCode H₂ H₁).hZ.submatrix (Equiv.prodComm C₁ V₂) hgpSwapEquiv := by
  ext ⟨c₁, v₂⟩ (⟨v₁, v₂'⟩ | ⟨c₁', c₂⟩)
  · simp [hgpSwapEquiv]
  · simp [hgpSwapEquiv]

/-- `hgpCSSCode H₁ H₂`'s `X`-check matrix is a coordinate reindexing of `hgpCSSCode H₂ᵀ H₁ᵀ`'s
`X`-check matrix. -/
theorem hgpHX_eq_submatrix_hgpHX_transpose (H₁ : Matrix C₁ V₁ (ZMod 2))
    (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    (hgpCSSCode H₁ H₂).hX =
      (hgpCSSCode H₂ᵀ H₁ᵀ).hX.submatrix (Equiv.prodComm C₁ V₂) hgpTransposeEquiv := by
  ext ⟨c₁, v₂⟩ (⟨v₁, v₂'⟩ | ⟨c₁', c₂⟩)
  · simp [hgpTransposeEquiv]
  · simp [hgpTransposeEquiv]

/-- `hgpCSSCode H₁ H₂`'s `Z`-check matrix is a coordinate reindexing of `hgpCSSCode H₂ᵀ H₁ᵀ`'s
`Z`-check matrix. -/
theorem hgpHZ_eq_submatrix_hgpHZ_transpose (H₁ : Matrix C₁ V₁ (ZMod 2))
    (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    (hgpCSSCode H₁ H₂).hZ =
      (hgpCSSCode H₂ᵀ H₁ᵀ).hZ.submatrix (Equiv.prodComm V₁ C₂) hgpTransposeEquiv := by
  ext ⟨v₁, c₂⟩ (⟨v₁', v₂⟩ | ⟨c₁, c₂'⟩)
  · simp [hgpTransposeEquiv]
  · simp [hgpTransposeEquiv]

/-- **Symmetry 1** (`X`/`Z` duality): the energy barrier of `pauliX x` in `hgpCSSCode H₁ H₂`
equals the energy barrier of `pauliZ (x ∘ hgpSwapEquiv.symm)` in `hgpCSSCode H₂ H₁`. -/
theorem pauliEnergyBarrier_hgp_swap12 (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (x : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) :
    pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliX x) =
      pauliEnergyBarrier (hgpGenerators H₂ H₁) (PauliOp.pauliZ (x ∘ hgpSwapEquiv.symm)) := by
  rw [hgpGenerators, hgpGenerators, pauliEnergyBarrier_css_pauliX_eq_classical,
    pauliEnergyBarrier_css_pauliZ_eq_classical, hgpHZ_eq_submatrix_hgpHX_swap H₁ H₂,
    classicalVecEnergyBarrier_submatrix]

/-- **Symmetry 1** on pure-`X` vs. pure-`Z` nontrivial logicality: `pauliX x` is a nontrivial
logical operator of `hgpCSSCode H₁ H₂` iff `pauliZ (x ∘ hgpSwapEquiv.symm)` is a nontrivial
logical operator of `hgpCSSCode H₂ H₁`. -/
theorem isNontrivialLogical_hgp_pauliX_iff_swap12 (H₁ : Matrix C₁ V₁ (ZMod 2))
    (H₂ : Matrix C₂ V₂ (ZMod 2)) (x : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) :
    (hgpCSSCode H₁ H₂).toStabilizerCode.IsNontrivialLogical (PauliOp.pauliX x) ↔
      (hgpCSSCode H₂ H₁).toStabilizerCode.IsNontrivialLogical
        (PauliOp.pauliZ (x ∘ hgpSwapEquiv.symm)) := by
  rw [isNontrivialLogical_css_pauliX_iff, isNontrivialLogical_css_pauliZ_iff]
  have hker : (hgpCSSCode H₁ H₂).hZ *ᵥ x = 0 ↔
      (hgpCSSCode H₂ H₁).hX *ᵥ (x ∘ hgpSwapEquiv.symm) = 0 := by
    rw [hgpHZ_eq_submatrix_hgpHX_swap H₁ H₂]
    constructor
    · intro h
      ext ⟨v₂, c₁⟩
      have hv := congrFun h (c₁, v₂)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Pi.zero_apply] at hv ⊢
      rw [← hv]
      exact (Fintype.sum_equiv hgpSwapEquiv _ _ fun q ↦ by simp).symm
    · intro h
      ext ⟨v₁, c₂⟩
      have hv := congrFun h (c₂, v₁)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Pi.zero_apply] at hv ⊢
      rw [← hv]
      exact Fintype.sum_equiv hgpSwapEquiv _ _ fun q ↦ by simp
  have hstab : x ∈ (hgpCSSCode H₁ H₂).hX.generatedBy ↔
      x ∘ hgpSwapEquiv.symm ∈ (hgpCSSCode H₂ H₁).hZ.generatedBy := by
    rw [hgpHX_eq_submatrix_hgpHZ_swap H₁ H₂, Matrix.mem_generatedBy_iff,
      Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a ∘ (Equiv.prodComm C₁ V₂).symm, ?_⟩
      ext q
      have hq := congrFun ha (hgpSwapEquiv.symm q)
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
        Equiv.apply_symm_apply] at hq ⊢
      rw [← hq]
      exact (Fintype.sum_equiv (Equiv.prodComm C₁ V₂) _ _ fun r ↦ by simp).symm
    · rintro ⟨b, hb⟩
      refine ⟨b ∘ Equiv.prodComm C₁ V₂, ?_⟩
      ext q
      have hq := congrFun hb (hgpSwapEquiv q)
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
        Equiv.symm_apply_apply] at hq ⊢
      rw [← hq]
      exact Fintype.sum_equiv (Equiv.prodComm C₁ V₂) _ _ fun r ↦ by simp
  exact and_congr hker (not_congr hstab)

/-- **Symmetry 2** (sector transpose): the energy barrier of `pauliZ (ofSectors Z₁ Z₂)` in
`hgpCSSCode H₁ H₂` equals that of `pauliZ (ofSectors Z₂ᵀ Z₁ᵀ)` in `hgpCSSCode H₂ᵀ H₁ᵀ`. -/
theorem pauliEnergyBarrier_hgp_transposeSwap (H₁ : Matrix C₁ V₁ (ZMod 2))
    (H₂ : Matrix C₂ V₂ (ZMod 2)) (Z₁ : Matrix V₁ V₂ (ZMod 2)) (Z₂ : Matrix C₁ C₂ (ZMod 2)) :
    pauliEnergyBarrier (hgpGenerators H₁ H₂) (PauliOp.pauliZ (ofSectors Z₁ Z₂)) =
      pauliEnergyBarrier (hgpGenerators H₂ᵀ H₁ᵀ) (PauliOp.pauliZ (ofSectors Z₂ᵀ Z₁ᵀ)) := by
  have hcomp : ofSectors Z₁ Z₂ ∘ hgpTransposeEquiv.symm = ofSectors Z₂ᵀ Z₁ᵀ := by
    ext (⟨c₂, c₁⟩ | ⟨v₂, v₁⟩) <;> rfl
  rw [hgpGenerators, hgpGenerators, pauliEnergyBarrier_css_pauliZ_eq_classical,
    pauliEnergyBarrier_css_pauliZ_eq_classical, hgpHX_eq_submatrix_hgpHX_transpose H₁ H₂,
    classicalVecEnergyBarrier_submatrix, hcomp]

end HGPSymmetries

/-! ### 4. Complementary coordinate sets, canonical logical-`Z` operators, and completeness -/

section CanonicalLogicals

variable {V C : Type*} [Fintype V] [Fintype C]

/-- A subset of coordinates `J : Set V` is a complementary coordinate set for a parity-check
matrix `H : Matrix C V (ZMod 2)` when `span {e_j | j ∈ J}` is a direct-sum complement to
`H.generatedBy = Im(Hᵀ)` inside `V → ZMod 2`. -/
def IsComplementCoordSet (H : Matrix C V (ZMod 2)) (J : Set V) : Prop :=
  (∀ u : V → ZMod 2, (∀ i ∉ J, u i = 0) → u ∈ H.generatedBy → u = 0) ∧
    (∀ v : V → ZMod 2, ∃ u w : V → ZMod 2,
      (∀ i ∉ J, u i = 0) ∧ w ∈ H.generatedBy ∧ v = u + w)

private lemma checkedBy_eq_euclideanDual_generatedBy
    (H : Matrix C V (ZMod 2)) : H.checkedBy = Submodule.euclideanDual H.generatedBy := by
  ext x
  rw [Matrix.mem_checkedBy_iff, Submodule.mem_euclideanDual]
  constructor
  · intro hx y hy
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    rw [← Matrix.dotProduct_mulVec, hx, dotProduct_zero]
  · intro h
    ext c
    have hrow : H.row c ∈ H.generatedBy := by
      classical
      rw [Matrix.mem_generatedBy_iff]
      refine ⟨Pi.single c (1 : ZMod 2), ?_⟩
      ext v
      simp only [Matrix.vecMul, dotProduct, Matrix.row_apply]
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    exact h (H.row c) hrow

/-- Every binary parity-check matrix `H : Matrix C V (ZMod 2)` admits a complementary coordinate
set `J : Set V` (namely any information set of `H.checkedBy`), with
`J.ncard = finrank H.checkedBy`. -/
theorem exists_isComplementCoordSet (H : Matrix C V (ZMod 2)) :
    ∃ J : Set V, IsComplementCoordSet H J ∧ J.ncard = Module.finrank (ZMod 2) H.checkedBy := by
  classical
  obtain ⟨J, _, hinfo⟩ := TauCeti.exists_isInformationSet H.checkedBy
  let U : Submodule (ZMod 2) (V → ZMod 2) :=
    { carrier := {u | ∀ i ∉ J, u i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hu hv i hi ↦ by simp [hu i hi, hv i hi]
      smul_mem' := fun c _ hu i hi ↦ by simp [hu i hi] }
  have hdisj : U ⊓ H.generatedBy = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨huU, huG⟩
    rw [Submodule.mem_bot]
    ext v
    by_cases hv : v ∈ J
    · let c : H.checkedBy := hinfo.equiv.symm (Pi.single ⟨v, hv⟩ (1 : ZMod 2))
      have hdot0 : u ⬝ᵥ (c : V → ZMod 2) = 0 := by
        have hdual : (c : V → ZMod 2) ∈ Submodule.euclideanDual H.generatedBy := by
          rw [← checkedBy_eq_euclideanDual_generatedBy]
          exact c.2
        exact (Submodule.mem_euclideanDual.mp hdual) u huG
      have hdotv : u ⬝ᵥ (c : V → ZMod 2) = u v := by
        rw [dotProduct, Finset.sum_eq_single v]
        · have hc : (c : V → ZMod 2) v = 1 := by
            have := hinfo.equiv_symm_apply (Pi.single ⟨v, hv⟩ (1 : ZMod 2)) ⟨v, hv⟩
            simpa [c] using this
          simp [hc]
        · intro w _ hwv
          by_cases hwJ : w ∈ J
          · have hc : (c : V → ZMod 2) w = 0 := by
              have := hinfo.equiv_symm_apply (Pi.single ⟨v, hv⟩ (1 : ZMod 2)) ⟨w, hwJ⟩
              have hne : (⟨w, hwJ⟩ : J) ≠ ⟨v, hv⟩ := fun h ↦ hwv (congrArg Subtype.val h)
              simpa [c, Pi.single_eq_of_ne hne] using this
            simp [hc]
          · simp [huU w hwJ]
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [← hdotv, hdot0]; rfl
    · exact huU v hv
  have hfinU : Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) H.checkedBy := by
    let eU : U ≃ₗ[ZMod 2] (J → ZMod 2) :=
      { toFun := fun u j ↦ u.1 j.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦
          ⟨fun v ↦ if h : v ∈ J then f ⟨v, h⟩ else 0, fun v hv ↦ by simp [hv]⟩
        left_inv := fun u ↦ by
          ext v
          by_cases hv : v ∈ J
          · simp [hv]
          · simp [hv, u.2 v hv]
        right_inv := fun f ↦ by ext ⟨v, hv⟩; simp [hv] }
    rw [eU.finrank_eq, ← hinfo.equiv.finrank_eq]
  have hsup : U ⊔ H.generatedBy = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U H.generatedBy
    rw [hdisj, finrank_bot, add_zero, hfinU, Matrix.finrank_checkedBy,
      Matrix.finrank_generatedBy] at hadd
    have hrk : H.rank ≤ Fintype.card V := by
      rw [← Matrix.finrank_generatedBy]
      exact (Submodule.finrank_le _).trans (by simp)
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  refine ⟨J, ⟨?_, ?_⟩, hinfo.ncard_eq_finrank⟩
  · intro u huU huG
    have hbot : u ∈ (⊥ : Submodule (ZMod 2) (V → ZMod 2)) := hdisj ▸ ⟨huU, huG⟩
    exact (Submodule.mem_bot (R := ZMod 2)).mp hbot
  · intro v
    have hmem : v ∈ U ⊔ H.generatedBy := hsup ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, hvuw⟩ := Submodule.mem_sup.mp hmem
    exact ⟨u, w, hu, hw, hvuw.symm⟩

/-- Every nonzero vector supported in a complementary coordinate set `J` of `H` lies outside
`H.generatedBy = Im(Hᵀ)` and hence has a codeword `L_c ∈ ker H` with nonzero inner product. -/
theorem exists_codeword_dotProduct_ne_zero {H : Matrix C V (ZMod 2)} {J : Set V}
    (hJ : IsComplementCoordSet H J) {u : V → ZMod 2}
    (huJ : ∀ i ∉ J, u i = 0) (hu0 : u ≠ 0) :
    ∃ L_c : V → ZMod 2, H *ᵥ L_c = 0 ∧ u ⬝ᵥ L_c ≠ 0 := by
  have hnot : u ∉ H.generatedBy := fun hmem ↦ hu0 (hJ.1 u huJ hmem)
  have hdual : H.checkedBy.euclideanDual = H.generatedBy := by
    rw [checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  rw [← hdual, Submodule.mem_euclideanDual] at hnot
  push Not at hnot
  obtain ⟨L_c, hLc_mem, hdot⟩ := hnot
  exact ⟨L_c, Matrix.mem_checkedBy_iff.mp hLc_mem, by simpa [dotProduct_comm] using hdot⟩

/-- Any unit vector `e_α` outside `H.generatedBy` admits a codeword `L_c ∈ ker H` with
`L_c α = 1`. -/
theorem exists_codeword_apply_eq_one [DecidableEq V] {H : Matrix C V (ZMod 2)} {α : V}
    (hα : Pi.single α (1 : ZMod 2) ∉ H.generatedBy) :
    ∃ L_c : V → ZMod 2, H *ᵥ L_c = 0 ∧ L_c α = 1 := by
  have hdual : H.checkedBy.euclideanDual = H.generatedBy := by
    rw [checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
  rw [← hdual, Submodule.mem_euclideanDual] at hα
  push Not at hα
  obtain ⟨L_c, hLc_mem, hdot⟩ := hα
  have hval : L_c α ≠ 0 := by
    simpa [dotProduct, Pi.single_apply] using hdot
  have h1 : L_c α = 1 := by
    have hcases : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact hcases (L_c α) hval
  exact ⟨L_c, Matrix.mem_checkedBy_iff.mp hLc_mem, h1⟩

omit [Fintype V] in
/-- If `J` is a complementary coordinate set of `H` and `α ∈ J`, then
`Pi.single α 1 ∉ H.generatedBy`. -/
theorem single_notMem_generatedBy_of_mem_complement [DecidableEq V] {H : Matrix C V (ZMod 2)}
    {J : Set V} (hJ : IsComplementCoordSet H J) {α : V} (hα : α ∈ J) :
    Pi.single α (1 : ZMod 2) ∉ H.generatedBy := by
  intro hmem
  have h0 : Pi.single α (1 : ZMod 2) = 0 :=
    hJ.1 _ (fun i hi ↦ Pi.single_eq_of_ne (fun heq ↦ hi (by subst heq; exact hα)) 1) hmem
  have h10 : (1 : ZMod 2) = 0 := by simpa using congrFun h0 α
  exact absurd h10 (by decide)

variable {V₁ C₁ V₂ C₂ : Type*}
  [Fintype V₁] [Fintype C₁] [Fintype V₂] [Fintype C₂]
  [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂] [DecidableEq C₂]

/-- A `Z`-type qubit vector `z` of `hgpCSSCode H₁ H₂` is a **canonical logical-`Z` operator**
(with respect to complementary coordinate sets `J₂ ⊆ V₂` of `H₂` and `I₁ ⊆ C₁` of `H₁ᵀ`) when
every column of `sectorOne z` lies in `ker H₁` and vanishes outside `J₂`, and every row of
`sectorTwo z` lies in `ker H₂ᵀ` and vanishes outside `I₁` (`\label{eq:logical_canonical}`,
`main.tex:158-164`). -/
def IsCanonicalZ (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (J₂ : Set V₂) (I₁ : Set C₁) (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) : Prop :=
  (∀ v₂ : V₂, H₁ *ᵥ (sectorOne z).col v₂ = 0) ∧
    (∀ v₁ : V₁, ∀ v₂ : V₂, v₂ ∉ J₂ → sectorOne z v₁ v₂ = 0) ∧
    (∀ c₁ : C₁, H₂ᵀ *ᵥ (sectorTwo z).row c₁ = 0) ∧
    (∀ c₁ : C₁, ∀ c₂ : C₂, c₁ ∉ I₁ → sectorTwo z c₁ c₂ = 0)

omit [Fintype C₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq C₁] [DecidableEq V₂]
  [DecidableEq C₂] in
/-- Characterization of `IsCanonicalZ`. -/
theorem isCanonicalZ_iff (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (J₂ : Set V₂) (I₁ : Set C₁) (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) :
    IsCanonicalZ H₁ H₂ J₂ I₁ z ↔
      (∀ v₂ : V₂, H₁ *ᵥ (sectorOne z).col v₂ = 0) ∧
        (∀ v₁ : V₁, ∀ v₂ : V₂, v₂ ∉ J₂ → sectorOne z v₁ v₂ = 0) ∧
        (∀ c₁ : C₁, H₂ᵀ *ᵥ (sectorTwo z).row c₁ = 0) ∧
        (∀ c₁ : C₁, ∀ c₂ : C₂, c₁ ∉ I₁ → sectorTwo z c₁ c₂ = 0) :=
  Iff.rfl

/-- An **elementary canonical logical-`Z` operator** (`main.tex:164, 174, 213, 355`) is a nonzero
canonical logical-`Z` operator supported either on a single column `V₁ × {α}` (`α ∈ J₂`) or on
a single row `{β} × C₂` (`β ∈ I₁`). -/
def IsElementaryCanonicalZ (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (J₂ : Set V₂) (I₁ : Set C₁) (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) : Prop :=
  (∃ (x : V₁ → ZMod 2) (α : V₂),
      H₁ *ᵥ x = 0 ∧ x ≠ 0 ∧ α ∈ J₂ ∧ z = ofSectors (colMatrix x α) 0) ∨
    (∃ (β : C₁) (b : C₂ → ZMod 2),
      β ∈ I₁ ∧ H₂ᵀ *ᵥ b = 0 ∧ b ≠ 0 ∧ z = ofSectors 0 (rowMatrix β b))

omit [Fintype C₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq C₂] in
/-- Characterization of `IsElementaryCanonicalZ`. -/
theorem isElementaryCanonicalZ_iff (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2))
    (J₂ : Set V₂) (I₁ : Set C₁) (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) :
    IsElementaryCanonicalZ H₁ H₂ J₂ I₁ z ↔
      (∃ (x : V₁ → ZMod 2) (α : V₂),
          H₁ *ᵥ x = 0 ∧ x ≠ 0 ∧ α ∈ J₂ ∧ z = ofSectors (colMatrix x α) 0) ∨
        (∃ (β : C₁) (b : C₂ → ZMod 2),
          β ∈ I₁ ∧ H₂ᵀ *ᵥ b = 0 ∧ b ≠ 0 ∧ z = ofSectors 0 (rowMatrix β b)) :=
  Iff.rfl

omit [Fintype C₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq C₂] in
/-- Every elementary canonical logical-`Z` operator is a nonzero canonical logical-`Z` operator. -/
theorem IsElementaryCanonicalZ.isCanonicalZ {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {J₂ : Set V₂} {I₁ : Set C₁}
    {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2} (hz : IsElementaryCanonicalZ H₁ H₂ J₂ I₁ z) :
    IsCanonicalZ H₁ H₂ J₂ I₁ z ∧ z ≠ 0 := by
  rcases hz with ⟨x, α, hx, hx0, hα, rfl⟩ | ⟨β, b, hβ, hb, hb0, rfl⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro v₂
      by_cases hv : v₂ = α
      · subst hv
        have hcol : (sectorOne (ofSectors (colMatrix x v₂) (0 : Matrix C₁ C₂ (ZMod 2)))).col v₂ =
            x := by ext v₁; simp
        rw [hcol]; exact hx
      · have hcol : (sectorOne (ofSectors (colMatrix x α) (0 : Matrix C₁ C₂ (ZMod 2)))).col v₂ =
            0 := by ext v₁; simp [hv]
        rw [hcol, Matrix.mulVec_zero]
    · intro v₁ v₂ hv₂
      have hne : v₂ ≠ α := fun h ↦ hv₂ (h ▸ hα)
      simp [hne]
    · intro c₁
      have hrow : (sectorTwo (ofSectors (colMatrix x α) (0 : Matrix C₁ C₂ (ZMod 2)))).row c₁ =
          0 := by ext c₂; rfl
      rw [hrow, Matrix.mulVec_zero]
    · intro c₁ c₂ _; simp
    · intro h0
      apply hx0
      ext v₁
      have := congrFun h0 (.inl (v₁, α))
      simpa using this
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro v₂
      have hcol : (sectorOne (ofSectors (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix β b))).col v₂ =
          0 := by ext v₁; rfl
      rw [hcol, Matrix.mulVec_zero]
    · intro v₁ v₂ _; simp
    · intro c₁
      by_cases hc : c₁ = β
      · subst hc
        have hrow : (sectorTwo (ofSectors (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix c₁ b))).row c₁ =
            b := by ext c₂; simp
        rw [hrow]; exact hb
      · have hrow : (sectorTwo (ofSectors (0 : Matrix V₁ V₂ (ZMod 2)) (rowMatrix β b))).row c₁ =
            0 := by ext c₂; simp [hc]
        rw [hrow, Matrix.mulVec_zero]
    · intro c₁ c₂ hc₁
      have hne : c₁ ≠ β := fun h ↦ hc₁ (h ▸ hβ)
      simp [hne]
    · intro h0
      apply hb0
      ext c₂
      have := congrFun h0 (.inr (β, c₂))
      simpa using this

/-- Every canonical logical-`Z` operator commutes with all `X`-checks (`hX *ᵥ z = 0`). -/
theorem IsCanonicalZ.mulVec_hX_eq_zero {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {J₂ : Set V₂} {I₁ : Set C₁}
    {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2} (hz : IsCanonicalZ H₁ H₂ J₂ I₁ z) :
    (hgpCSSCode H₁ H₂).hX *ᵥ z = 0 := by
  have h1 : H₁ * sectorOne z = 0 := by
    ext c₁ v₂
    have := congrFun (hz.1 v₂) c₁
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have h2 : sectorTwo z * H₂ = 0 := by
    ext c₁ v₂
    have := congrFun (hz.2.2.1 c₁) v₂
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
  have hr : reshapeVec ((hgpCSSCode H₁ H₂).hX *ᵥ z) = 0 := by
    rw [← ofSectors_sectors z, reshapeVec_hgpHX_mulVec, h1, h2, add_zero]
  ext ⟨c₁, v₂⟩
  simpa using congrFun (congrFun hr c₁) v₂

/-- A canonical logical-`Z` operator lies in the `Z`-stabilizer group iff it is `0`. -/
theorem IsCanonicalZ.mem_hZ_generatedBy_iff {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {J₂ : Set V₂} {I₁ : Set C₁}
    (hJ₂ : IsComplementCoordSet H₂ J₂) (hI₁ : IsComplementCoordSet H₁ᵀ I₁)
    {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2} (hz : IsCanonicalZ H₁ H₂ J₂ I₁ z) :
    z ∈ (hgpCSSCode H₁ H₂).hZ.generatedBy ↔ z = 0 := by
  refine ⟨fun hmem ↦ ?_, fun h0 ↦ h0 ▸ (hgpCSSCode H₁ H₂).hZ.generatedBy.zero_mem⟩
  rw [← ofSectors_sectors z, mem_hgp_hZ_generatedBy_iff] at hmem
  obtain ⟨A, hA1, hA2⟩ := hmem
  have hZ1 : sectorOne z = 0 := by
    ext v₁ v₂
    have hrow_mem : (sectorOne z).row v₁ ∈ H₂.generatedBy := by
      rw [Matrix.mem_generatedBy_iff]
      refine ⟨A.row v₁, ?_⟩
      ext w
      have := congrFun (congrFun hA1 v₁) w
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using this.symm
    have hrow0 : (sectorOne z).row v₁ = 0 :=
      hJ₂.1 _ (fun w hw ↦ hz.2.1 v₁ w hw) hrow_mem
    exact congrFun hrow0 v₂
  have hZ2 : sectorTwo z = 0 := by
    ext c₁ c₂
    have hcol_mem : (sectorTwo z).col c₂ ∈ H₁ᵀ.generatedBy := by
      rw [Matrix.mem_generatedBy_iff]
      refine ⟨A.col c₂, ?_⟩
      ext r
      have := congrFun (congrFun hA2 r) c₂
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply, mul_comm] using this.symm
    have hcol0 : (sectorTwo z).col c₂ = 0 :=
      hI₁.1 _ (fun r hr ↦ hz.2.2.2 r c₂ hr) hcol_mem
    exact congrFun hcol0 c₁
  rw [← ofSectors_sectors z, hZ1, hZ2, ofSectors_zero]

/-- **Completeness and Uniqueness of Canonical Logical-`Z` Operators** (`main.tex:158-164`):
every `Z`-normalizer vector `z ∈ ker H_X` is congruent modulo `Z`-stabilizers (`hZ.generatedBy`)
to a unique canonical logical-`Z` operator `z₀`. -/
theorem exists_unique_canonicalZ_equiv {H₁ : Matrix C₁ V₁ (ZMod 2)}
    {H₂ : Matrix C₂ V₂ (ZMod 2)} {J₂ : Set V₂} {I₁ : Set C₁}
    (hJ₂ : IsComplementCoordSet H₂ J₂) (hI₁ : IsComplementCoordSet H₁ᵀ I₁)
    {z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2} (hz : (hgpCSSCode H₁ H₂).hX *ᵥ z = 0) :
    ∃! z₀ : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2,
      IsCanonicalZ H₁ H₂ J₂ I₁ z₀ ∧ z + z₀ ∈ (hgpCSSCode H₁ H₂).hZ.generatedBy := by
  classical
  -- Step 1: reduce each row of `sectorOne z` into `J₂` via `A * H₂`.
  have hrow_decomp : ∀ v₁ : V₁, ∃ a : C₂ → ZMod 2,
      ∀ v₂ ∉ J₂, sectorOne z v₁ v₂ + (a ᵥ* H₂) v₂ = 0 := by
    intro v₁
    obtain ⟨u, w, huJ, hwG, heq⟩ := hJ₂.2 ((sectorOne z).row v₁)
    obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hwG
    refine ⟨a, fun v₂ hv₂ ↦ ?_⟩
    have hval := congrFun heq v₂
    have haw := congrFun ha v₂
    simp only [Matrix.row_apply, Pi.add_apply] at hval
    rw [hval, huJ v₂ hv₂, zero_add, haw, zmod2_add_self]
  let A : Matrix V₁ C₂ (ZMod 2) := Matrix.of fun v₁ c₂ ↦ (hrow_decomp v₁).choose c₂
  let Z1' : Matrix V₁ V₂ (ZMod 2) := sectorOne z + A * H₂
  let Z2' : Matrix C₁ C₂ (ZMod 2) := sectorTwo z + H₁ * A
  have hZ1'_J2 : ∀ v₁ : V₁, ∀ v₂ ∉ J₂, Z1' v₁ v₂ = 0 := by
    intro v₁ v₂ hv₂
    have hspec := (hrow_decomp v₁).choose_spec v₂ hv₂
    simpa [Z1', A, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hspec
  have hker0 : H₁ * sectorOne z + sectorTwo z * H₂ = 0 := by
    rw [← reshapeVec_hgpHX_mulVec, ofSectors_sectors, hz]
    ext c₁ v₂; rfl
  have hker' : H₁ * Z1' + Z2' * H₂ = 0 := by
    have h2zero : H₁ * A * H₂ + H₁ * A * H₂ = 0 := by
      ext c₁ v₂; exact zmod2_add_self _
    calc H₁ * Z1' + Z2' * H₂
        = H₁ * sectorOne z + H₁ * (A * H₂) + (sectorTwo z * H₂ + (H₁ * A) * H₂) := by
            simp only [Z1', Z2', Matrix.mul_add, Matrix.add_mul]
      _ = (H₁ * sectorOne z + sectorTwo z * H₂) + (H₁ * A * H₂ + H₁ * A * H₂) := by
            rw [Matrix.mul_assoc]; abel
      _ = 0 := by rw [hker0, h2zero, add_zero]
  have hH1Z1' : H₁ * Z1' = 0 := by
    ext c₁ v₂
    have hrow_J2 : ∀ w ∉ J₂, (H₁ * Z1').row c₁ w = 0 := by
      intro w hw
      simp only [Matrix.row_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun v₁ _ ↦ by simp [hZ1'_J2 v₁ w hw]
    have hrow_mem : (H₁ * Z1').row c₁ ∈ H₂.generatedBy := by
      rw [Matrix.mem_generatedBy_iff]
      refine ⟨Z2'.row c₁, ?_⟩
      ext w
      have h0 := congrFun (congrFun hker' c₁) w
      have heq := zmod2_eq_of_add_eq_zero h0
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using heq.symm
    exact congrFun (hJ₂.1 _ hrow_J2 hrow_mem) v₂
  have hZ2'H2 : Z2' * H₂ = 0 := by
    rw [hH1Z1', zero_add] at hker'
    exact hker'
  -- Step 2: build linear retraction `T : Matrix V₁ C₁ (ZMod 2)` projecting along `I₁`.
  have hbasis_decomp : ∀ c₁ : C₁, ∃ t : V₁ → ZMod 2,
      ∀ r ∉ I₁, (Pi.single c₁ (1 : ZMod 2) : C₁ → ZMod 2) r + (H₁ *ᵥ t) r = 0 := by
    intro c₁
    obtain ⟨u, w, huI, hwG, heq⟩ := hI₁.2 (Pi.single c₁ (1 : ZMod 2))
    obtain ⟨t, ht⟩ := Matrix.mem_generatedBy_iff.mp hwG
    refine ⟨t, fun r hr ↦ ?_⟩
    have hval := congrFun heq r
    have htw : (H₁ *ᵥ t) r = w r := by
      have := congrFun ht r
      simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using this
    simp only [Pi.add_apply] at hval
    rw [hval, huI r hr, zero_add, htw, zmod2_add_self]
  let T : Matrix V₁ C₁ (ZMod 2) := Matrix.of fun v₁ c₁ ↦ (hbasis_decomp c₁).choose v₁
  let B : Matrix V₁ C₂ (ZMod 2) := T * Z2'
  let Z2'' : Matrix C₁ C₂ (ZMod 2) := Z2' + H₁ * B
  have hBH2 : B * H₂ = 0 := by
    rw [Matrix.mul_assoc, hZ2'H2, Matrix.mul_zero]
  have hZ2''H2 : Z2'' * H₂ = 0 := by
    have hH1BH2 : H₁ * B * H₂ = 0 := by rw [Matrix.mul_assoc, hBH2, Matrix.mul_zero]
    rw [Matrix.add_mul, hZ2'H2, hH1BH2, add_zero]
  have hZ2''_I1 : ∀ r ∉ I₁, ∀ c₂ : C₂, Z2'' r c₂ = 0 := by
    intro r hr c₂
    have hH1T : ∀ c₁ : C₁,
        (Pi.single c₁ (1 : ZMod 2) : C₁ → ZMod 2) r + (H₁ * T) r c₁ = 0 := by
      intro c₁
      have hspec := (hbasis_decomp c₁).choose_spec r hr
      simpa [T, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hspec
    have hcalc : Z2'' r c₂ =
        ∑ c₁ : C₁, ((Pi.single c₁ (1 : ZMod 2) : C₁ → ZMod 2) r + (H₁ * T) r c₁) * Z2' c₁ c₂ := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : (∑ c₁ : C₁, (Pi.single c₁ (1 : ZMod 2) : C₁ → ZMod 2) r * Z2' c₁ c₂) =
          Z2' r c₂ := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro c₁ _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact absurd (Finset.mem_univ r) h
      have h2 : (∑ c₁ : C₁, (H₁ * T) r c₁ * Z2' c₁ c₂) = (H₁ * B) r c₂ := by
        have hassoc : H₁ * B = (H₁ * T) * Z2' := by simp only [B, Matrix.mul_assoc]
        rw [hassoc, Matrix.mul_apply]
      rw [h1, h2]
      rfl
    rw [hcalc]
    exact Finset.sum_eq_zero fun c₁ _ ↦ by rw [hH1T c₁, zero_mul]
  let z₀ : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2 := ofSectors Z1' Z2''
  have hcan : IsCanonicalZ H₁ H₂ J₂ I₁ z₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v₂; ext c₁
      have := congrFun (congrFun hH1Z1' c₁) v₂
      simpa [z₀, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    · intro v₁ v₂ hv₂; simpa [z₀] using hZ1'_J2 v₁ v₂ hv₂
    · intro c₁; ext v₂
      have h0 : (Z2'' * H₂) c₁ v₂ = 0 := congrFun (congrFun hZ2''H2 c₁) v₂
      rw [Matrix.mul_apply] at h0
      simp only [z₀, sectorTwo_ofSectors, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.row_apply, Pi.zero_apply]
      rw [← h0]
      exact Finset.sum_congr rfl fun c₂ _ ↦ mul_comm _ _
    · intro c₁ c₂ hc₁; simpa [z₀] using hZ2''_I1 c₁ hc₁ c₂
  have hdiff : z + z₀ ∈ (hgpCSSCode H₁ H₂).hZ.generatedBy := by
    have heq : z + z₀ = ofSectors ((A + B) * H₂) (H₁ * (A + B)) := by
      ext (⟨v₁, v₂⟩ | ⟨c₁, c₂⟩)
      · simp only [z₀, Z1', Pi.add_apply, ofSectors_inl, Matrix.add_apply, Matrix.add_mul, hBH2,
          add_zero, sectorOne_apply]
        rw [← add_assoc, zmod2_add_self, zero_add]
      · simp only [z₀, Z2'', Z2', Pi.add_apply, ofSectors_inr, Matrix.add_apply, Matrix.mul_add,
          sectorTwo_apply]
        rw [← add_assoc, ← add_assoc, zmod2_add_self, zero_add]
    rw [heq, mem_hgp_hZ_generatedBy_iff]
    exact ⟨A + B, rfl, rfl⟩
  refine ⟨z₀, ⟨hcan, hdiff⟩, ?_⟩
  intro z₁ ⟨hcan₁, hdiff₁⟩
  have hsum_can : IsCanonicalZ H₁ H₂ J₂ I₁ (z₁ + z₀) :=
    ⟨fun v₂ ↦ by
        have hcol : (sectorOne (z₁ + z₀)).col v₂ = (sectorOne z₁).col v₂ + (sectorOne z₀).col v₂ :=
          rfl
        rw [hcol, Matrix.mulVec_add, hcan₁.1 v₂, hcan.1 v₂, add_zero],
      fun v₁ v₂ hv₂ ↦ by
        change sectorOne z₁ v₁ v₂ + sectorOne z₀ v₁ v₂ = 0
        rw [hcan₁.2.1 v₁ v₂ hv₂, hcan.2.1 v₁ v₂ hv₂, add_zero],
      fun c₁ ↦ by
        have hrow : (sectorTwo (z₁ + z₀)).row c₁ = (sectorTwo z₁).row c₁ + (sectorTwo z₀).row c₁ :=
          rfl
        rw [hrow, Matrix.mulVec_add, hcan₁.2.2.1 c₁, hcan.2.2.1 c₁, add_zero],
      fun c₁ c₂ hc₁ ↦ by
        change sectorTwo z₁ c₁ c₂ + sectorTwo z₀ c₁ c₂ = 0
        rw [hcan₁.2.2.2 c₁ c₂ hc₁, hcan.2.2.2 c₁ c₂ hc₁, add_zero]⟩
  have hsum_stab : z₁ + z₀ ∈ (hgpCSSCode H₁ H₂).hZ.generatedBy := by
    have heq : z₁ + z₀ = (z + z₁) + (z + z₀) := by
      ext q; simp only [Pi.add_apply]
      have hzz : z q + z q = 0 := zmod2_add_self _
      calc z₁ q + z₀ q = (z q + z q) + z₁ q + z₀ q := by rw [hzz, zero_add]
        _ = (z q + z₁ q) + (z q + z₀ q) := by ring
    rw [heq]
    exact (hgpCSSCode H₁ H₂).hZ.generatedBy.add_mem hdiff₁ hdiff
  have hzero : z₁ + z₀ = 0 := (hsum_can.mem_hZ_generatedBy_iff hJ₂ hI₁).mp hsum_stab
  ext q
  exact zmod2_eq_of_add_eq_zero (congrFun hzero q)

/-- Exact logical dimension of `hgpCSSCode H₁ H₂` (`main.tex:154`):
`k = k₁ * k₂ + k₁ᵀ * k₂ᵀ`. -/
theorem hgp_numLogicalQubits_eq (H₁ : Matrix C₁ V₁ (ZMod 2)) (H₂ : Matrix C₂ V₂ (ZMod 2)) :
    (hgpCSSCode H₁ H₂).toStabilizerCode.numLogicalQubits =
      Module.finrank (ZMod 2) H₁.checkedBy * Module.finrank (ZMod 2) H₂.checkedBy +
        Module.finrank (ZMod 2) H₁ᵀ.checkedBy * Module.finrank (ZMod 2) H₂ᵀ.checkedBy := by
  classical
  obtain ⟨J₂, hJ₂, hcardJ₂⟩ := exists_isComplementCoordSet H₂
  obtain ⟨I₁, hI₁, hcardI₁⟩ := exists_isComplementCoordSet H₁ᵀ
  let C := hgpCSSCode H₁ H₂
  have hcan0 : IsCanonicalZ H₁ H₂ J₂ I₁ 0 :=
    ⟨fun v₂ ↦ by
        have hcol : (sectorOne (0 : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2)).col v₂ = 0 := rfl
        rw [hcol, Matrix.mulVec_zero],
      fun _ _ _ ↦ rfl,
      fun c₁ ↦ by
        have hrow : (sectorTwo (0 : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2)).row c₁ = 0 := rfl
        rw [hrow, Matrix.mulVec_zero],
      fun _ _ _ ↦ rfl⟩
  let CanZ : Submodule (ZMod 2) ((V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) :=
    { carrier := {z | IsCanonicalZ H₁ H₂ J₂ I₁ z}
      zero_mem' := hcan0
      add_mem' := fun {z w} hz hw ↦
        ⟨fun v₂ ↦ by
            change H₁ *ᵥ ((sectorOne z).col v₂ + (sectorOne w).col v₂) = 0
            rw [Matrix.mulVec_add, hz.1 v₂, hw.1 v₂, add_zero],
          fun v₁ v₂ hv₂ ↦ by
            change sectorOne z v₁ v₂ + sectorOne w v₁ v₂ = 0
            rw [hz.2.1 v₁ v₂ hv₂, hw.2.1 v₁ v₂ hv₂, add_zero],
          fun c₁ ↦ by
            change H₂ᵀ *ᵥ ((sectorTwo z).row c₁ + (sectorTwo w).row c₁) = 0
            rw [Matrix.mulVec_add, hz.2.2.1 c₁, hw.2.2.1 c₁, add_zero],
          fun c₁ c₂ hc₁ ↦ by
            change sectorTwo z c₁ c₂ + sectorTwo w c₁ c₂ = 0
            rw [hz.2.2.2 c₁ c₂ hc₁, hw.2.2.2 c₁ c₂ hc₁, add_zero]⟩
      smul_mem' := fun c {z} hz ↦ by
        have hc : c = 0 ∨ c = 1 := by revert c; decide
        rcases hc with rfl | rfl
        · simpa using hcan0
        · simpa using hz }
  have hle_ker : CanZ ≤ C.hX.checkedBy := fun z hz ↦
    Matrix.mem_checkedBy_iff.mpr hz.mulVec_hX_eq_zero
  have hle_stab : C.hZ.generatedBy ≤ C.hX.checkedBy :=
    Matrix.generatedBy_le_checkedBy_iff.mpr C.orth
  have hinf : CanZ ⊓ C.hZ.generatedBy = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hzC, hzS⟩
    exact (Submodule.mem_bot (R := ZMod 2)).mpr ((hzC.mem_hZ_generatedBy_iff hJ₂ hI₁).mp hzS)
  have hsup : CanZ ⊔ C.hZ.generatedBy = C.hX.checkedBy := by
    refine le_antisymm (sup_le hle_ker hle_stab) fun z hz ↦ ?_
    obtain ⟨z₀, ⟨hcan, hdiff⟩, _⟩ :=
      exists_unique_canonicalZ_equiv hJ₂ hI₁ (Matrix.mem_checkedBy_iff.mp hz)
    have heq : z = z₀ + (z + z₀) := by
      ext q
      simp only [Pi.add_apply]
      rw [add_comm (z q) (z₀ q), ← add_assoc, zmod2_add_self, zero_add]
    rw [heq]
    exact Submodule.add_mem_sup hcan hdiff
  have hfin_can : Module.finrank (ZMod 2) CanZ =
      Module.finrank (ZMod 2) H₁.checkedBy * Module.finrank (ZMod 2) H₂.checkedBy +
        Module.finrank (ZMod 2) H₁ᵀ.checkedBy * Module.finrank (ZMod 2) H₂ᵀ.checkedBy := by
    let e : CanZ ≃ₗ[ZMod 2] ((J₂ → H₁.checkedBy) × (I₁ → H₂ᵀ.checkedBy)) :=
      { toFun := fun z ↦
          (fun j ↦ ⟨(sectorOne z.1).col j.1, Matrix.mem_checkedBy_iff.mpr (z.2.1 j.1)⟩,
           fun i ↦ ⟨(sectorTwo z.1).row i.1, Matrix.mem_checkedBy_iff.mpr (z.2.2.2.1 i.1)⟩)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun p ↦
          ⟨ofSectors
              (Matrix.of fun v₁ v₂ ↦ if h : v₂ ∈ J₂ then (p.1 ⟨v₂, h⟩).1 v₁ else 0)
              (Matrix.of fun c₁ c₂ ↦ if h : c₁ ∈ I₁ then (p.2 ⟨c₁, h⟩).1 c₂ else 0),
            ⟨fun v₂ ↦ by
                by_cases h : v₂ ∈ J₂
                · have hcol : (sectorOne (ofSectors
                      (Matrix.of fun v₁ v₂ ↦ if h : v₂ ∈ J₂ then (p.1 ⟨v₂, h⟩).1 v₁ else 0)
                      (Matrix.of fun c₁ c₂ ↦ if h : c₁ ∈ I₁ then (p.2 ⟨c₁, h⟩).1 c₂ else 0))).col
                      v₂ = (p.1 ⟨v₂, h⟩).1 := by ext v₁; simp [h]
                  rw [hcol]
                  exact Matrix.mem_checkedBy_iff.mp (p.1 ⟨v₂, h⟩).2
                · have hcol : (sectorOne (ofSectors
                      (Matrix.of fun v₁ v₂ ↦ if h : v₂ ∈ J₂ then (p.1 ⟨v₂, h⟩).1 v₁ else 0)
                      (Matrix.of fun c₁ c₂ ↦ if h : c₁ ∈ I₁ then (p.2 ⟨c₁, h⟩).1 c₂ else 0))).col
                      v₂ = 0 := by ext v₁; simp [h]
                  rw [hcol, Matrix.mulVec_zero],
              fun v₁ v₂ hv₂ ↦ by simp [hv₂],
              fun c₁ ↦ by
                by_cases h : c₁ ∈ I₁
                · have hrow : (sectorTwo (ofSectors
                      (Matrix.of fun v₁ v₂ ↦ if h : v₂ ∈ J₂ then (p.1 ⟨v₂, h⟩).1 v₁ else 0)
                      (Matrix.of fun c₁ c₂ ↦ if h : c₁ ∈ I₁ then (p.2 ⟨c₁, h⟩).1 c₂ else 0))).row
                      c₁ = (p.2 ⟨c₁, h⟩).1 := by ext c₂; simp [h]
                  rw [hrow]
                  exact Matrix.mem_checkedBy_iff.mp (p.2 ⟨c₁, h⟩).2
                · have hrow : (sectorTwo (ofSectors
                      (Matrix.of fun v₁ v₂ ↦ if h : v₂ ∈ J₂ then (p.1 ⟨v₂, h⟩).1 v₁ else 0)
                      (Matrix.of fun c₁ c₂ ↦ if h : c₁ ∈ I₁ then (p.2 ⟨c₁, h⟩).1 c₂ else 0))).row
                      c₁ = 0 := by ext c₂; simp [h]
                  rw [hrow, Matrix.mulVec_zero],
              fun c₁ c₂ hc₁ ↦ by simp [hc₁]⟩⟩
        left_inv := fun z ↦ by
          ext (⟨v₁, v₂⟩ | ⟨c₁, c₂⟩)
          · by_cases h : v₂ ∈ J₂
            · simp [h]
            · simp only [ofSectors_inl, Matrix.of_apply]
              split_ifs
              exact (z.2.2.1 v₁ v₂ h).symm
          · by_cases h : c₁ ∈ I₁
            · simp [h]
            · simp only [ofSectors_inr, Matrix.of_apply]
              split_ifs
              exact (z.2.2.2.2 c₁ c₂ h).symm
        right_inv := fun p ↦ by
          ext
          · simp
          · simp }
    have hcard1 : Fintype.card J₂ = Module.finrank (ZMod 2) H₂.checkedBy := by
      rw [← hcardJ₂, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have hcard2 : Fintype.card I₁ = Module.finrank (ZMod 2) H₁ᵀ.checkedBy := by
      rw [← hcardI₁, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, hcard1, hcard2, mul_comm (Module.finrank (ZMod 2) H₂.checkedBy)]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq CanZ C.hZ.generatedBy
  rw [hsup, hinf, finrank_bot, add_zero, Matrix.finrank_checkedBy, Matrix.finrank_generatedBy,
    hfin_can] at hadd
  rw [C.numLogicalQubits_toStabilizerCode]
  omega

omit [DecidableEq V₁] [DecidableEq C₂] in
/-- Basis-expansion equivalence with `\label{eq:logical_canonical}` (`main.tex:158-163`): given
bases `xBasis` of
`ker H₁` and `bBasis` of `ker H₂ᵀ`, `IsCanonicalZ H₁ H₂ J₂ I₁ z` holds iff `z` is a linear
combination `∑ k, ∑ j ∈ J₂, λ k j • (x_k ⊗ e_j)` in sector 1 and
`∑ ℓ ∈ I₁, ∑ m, κ ℓ m • (e_ℓ ⊗ b_m)` in sector 2. -/
theorem isCanonicalZ_iff_basis_expansion {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {H₁ : Matrix C₁ V₁ (ZMod 2)} {H₂ : Matrix C₂ V₂ (ZMod 2)}
    (xBasis : Module.Basis ι₁ (ZMod 2) H₁.checkedBy)
    (bBasis : Module.Basis ι₂ (ZMod 2) H₂ᵀ.checkedBy)
    {J₂ : Set V₂} {I₁ : Set C₁} (z : (V₁ × V₂) ⊕ (C₁ × C₂) → ZMod 2) :
    IsCanonicalZ H₁ H₂ J₂ I₁ z ↔
      ∃ (lam : ι₁ → V₂ → ZMod 2) (kap : C₁ → ι₂ → ZMod 2),
        (∀ k, ∀ j ∉ J₂, lam k j = 0) ∧
        (∀ l ∉ I₁, ∀ m, kap l m = 0) ∧
        sectorOne z = ∑ k : ι₁, ∑ j : V₂, lam k j • colMatrix (xBasis k : V₁ → ZMod 2) j ∧
        sectorTwo z = ∑ l : C₁, ∑ m : ι₂, kap l m • rowMatrix l (bBasis m : C₂ → ZMod 2) := by
  constructor
  · intro hz
    let lam : ι₁ → V₂ → ZMod 2 := fun k j ↦
      xBasis.repr ⟨(sectorOne z).col j, Matrix.mem_checkedBy_iff.mpr (hz.1 j)⟩ k
    let kap : C₁ → ι₂ → ZMod 2 := fun l m ↦
      bBasis.repr ⟨(sectorTwo z).row l, Matrix.mem_checkedBy_iff.mpr (hz.2.2.1 l)⟩ m
    refine ⟨lam, kap, ?_, ?_, ?_, ?_⟩
    · intro k j hj
      have hcol0 : (⟨(sectorOne z).col j, Matrix.mem_checkedBy_iff.mpr (hz.1 j)⟩ : H₁.checkedBy) =
          0 := by
        ext v₁; exact hz.2.1 v₁ j hj
      simp [lam, hcol0]
    · intro l hl m
      have hrow0 : (⟨(sectorTwo z).row l, Matrix.mem_checkedBy_iff.mpr (hz.2.2.1 l)⟩ :
          H₂ᵀ.checkedBy) = 0 := by
        ext c₂; exact hz.2.2.2 l c₂ hl
      simp [kap, hrow0]
    · ext v₁ v₂
      simp only [Matrix.sum_apply, Matrix.smul_apply, colMatrix_apply, smul_eq_mul]
      have hinner : ∀ k : ι₁,
          (∑ j : V₂, lam k j * if v₂ = j then (xBasis k : V₁ → ZMod 2) v₁ else 0) =
          lam k v₂ * (xBasis k : V₁ → ZMod 2) v₁ := fun k ↦ by
        rw [Finset.sum_eq_single v₂]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ v₂) h
      simp_rw [hinner]
      have hrepr := congrArg (fun u : H₁.checkedBy ↦ (u : V₁ → ZMod 2) v₁)
        (xBasis.sum_repr ⟨(sectorOne z).col v₂, Matrix.mem_checkedBy_iff.mpr (hz.1 v₂)⟩)
      rw [Submodule.coe_sum, Finset.sum_apply] at hrepr
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hrepr
      exact hrepr.symm
    · ext c₁ c₂
      simp only [Matrix.sum_apply, Matrix.smul_apply, rowMatrix_apply, smul_eq_mul]
      rw [Finset.sum_eq_single c₁]
      · simp only [↓reduceIte]
        have hrepr := congrArg (fun u : H₂ᵀ.checkedBy ↦ (u : C₂ → ZMod 2) c₂)
          (bBasis.sum_repr ⟨(sectorTwo z).row c₁, Matrix.mem_checkedBy_iff.mpr (hz.2.2.1 c₁)⟩)
        rw [Submodule.coe_sum, Finset.sum_apply] at hrepr
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hrepr
        exact hrepr.symm
      · intro l _ hne
        exact Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ c₁) h
  · rintro ⟨lam, kap, hlam, hkap, hZ1, hZ2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v₂
      have hcol : (sectorOne z).col v₂ = ∑ k : ι₁, lam k v₂ • (xBasis k : V₁ → ZMod 2) := by
        ext v₁
        rw [Matrix.col_apply, hZ1]
        simp only [Matrix.sum_apply, Matrix.smul_apply, colMatrix_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single v₂]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ v₂) h
      rw [hcol, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mem_checkedBy_iff.mp (xBasis k).2, smul_zero]
    · intro v₁ v₂ hv₂
      rw [hZ1]
      simp only [Matrix.sum_apply, Matrix.smul_apply, colMatrix_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : v₂ = j
      · subst hj; simp [hlam k v₂ hv₂]
      · simp [hj]
    · intro c₁
      have hrow : (sectorTwo z).row c₁ = ∑ m : ι₂, kap c₁ m • (bBasis m : C₂ → ZMod 2) := by
        ext c₂
        rw [Matrix.row_apply, hZ2]
        simp only [Matrix.sum_apply, Matrix.smul_apply, rowMatrix_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single c₁]
        · simp
        · intro l _ hne; exact Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ c₁) h
      rw [hrow, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mem_checkedBy_iff.mp (bBasis m).2, smul_zero]
    · intro c₁ c₂ hc₁
      rw [hZ2]
      simp only [Matrix.sum_apply, Matrix.smul_apply, rowMatrix_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hl : c₁ = l
      · subst hl; simp [hkap c₁ hc₁ m]
      · simp [hl]

end CanonicalLogicals

end Papers.arxiv_2407_20526
