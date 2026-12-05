module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02473.Defs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-!
# Reduced Density Matrices, Schmidt Rank via Marginal Rank, and the |W⟩ Counterexample

Formalizes Section 5 inside `Papers.«arxiv-2411.02473»`:
1. Bipartite reduced density matrices (`thm:reduced`) in standard and orthonormal bases.
2. Tripartite (`thm:reducedTripartite`) and `n`-partite subset reduced density matrices.
3. Equality between positive-coefficient Schmidt rank and reduced-density-matrix rank (`n ≥ 2`),
   plus the `n = 1` case.
4. Schmidt-number inequality `|(schmidtNumber φ : ℤ) - (schmidtNumber γ : ℤ)| ≤ schmidtNumber ψ`
   for `ψ = α • φ + β • γ` (`α ≠ 0`, `β ≠ 0`).
5. The `|W⟩` observation: `wState` is normalized and spans `ket001`, `ket010`, `ket100` (each of
   Schmidt rank `1`), yet `¬ IsSchmidtDecomposable wState`.

## Source correspondence
`main.tex` (`arXiv:2411.02473v5`), Section 5. Theorem 13 (`schmidtNumber_linear_comb_ge_abs_sub`)
includes the nonzero scalar hypotheses `α ≠ 0` and `β ≠ 0` used in the rank-scaling step.
-/

public section

namespace Papers.arxiv_2411_02473

open scoped BigOperators ComplexOrder Matrix

/-! ### 1. Bipartite reduced density matrices (`thm:reduced`) -/

/-- State vector on `Fin dA × Fin dB` associated to a bipartite coefficient matrix `A`. -/
def bipartiteCoeffMatrix {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dB) ℂ) :
    Fin dA × Fin dB → ℂ := fun p ↦ A p.1 p.2

/-- Definitional expansion of `bipartiteCoeffMatrix`. -/
theorem bipartiteCoeffMatrix_def {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dB) ℂ) :
    bipartiteCoeffMatrix A = fun p ↦ A p.1 p.2 := by rfl

/-- Entrywise evaluation of `bipartiteCoeffMatrix`. -/
@[simp, grind =]
theorem bipartiteCoeffMatrix_apply {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dB) ℂ)
    (p : Fin dA × Fin dB) : bipartiteCoeffMatrix A p = A p.1 p.2 := by rfl

/-- Bipartite reduced density matrix on `A` in the standard basis: `ρ^A = A * Aᴴ`. -/
theorem partialTraceRight_pureDensity_bipartite {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dB) ℂ) :
    Matrix.partialTraceRight (pureDensity (fun p : Fin dA × Fin dB ↦ A p.1 p.2)) = A * Aᴴ := by
  ext i k; simp [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Matrix identity `(Aᴴ * A)ᵀ = Aᵀ * (Aᵀ)ᴴ`. -/
theorem transpose_conjTranspose_mul_self {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dB) ℂ) :
    (Aᴴ * A)ᵀ = Aᵀ * (Aᵀ)ᴴ := by
  ext j l; simp [Matrix.mul_apply, mul_comm]

/-- Bipartite reduced density matrix on `B` in the standard basis: `ρ^B = (Aᴴ * A)ᵀ`. -/
theorem partialTraceLeft_pureDensity_bipartite {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dB) ℂ) :
    Matrix.partialTraceLeft (pureDensity (fun p : Fin dA × Fin dB ↦ A p.1 p.2)) =
      (Aᴴ * A)ᵀ := by
  ext j l; simp [Matrix.partialTraceLeft_apply, Matrix.mul_apply, mul_comm]

/-- Bipartite reduced density matrix on `B` in transpose form: `ρ^B = Aᵀ * (Aᵀ)ᴴ`. -/
theorem partialTraceLeft_pureDensity_bipartite_eq_transpose {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dB) ℂ) :
    Matrix.partialTraceLeft (pureDensity (fun p : Fin dA × Fin dB ↦ A p.1 p.2)) =
      Aᵀ * (Aᵀ)ᴴ := by
  rw [partialTraceLeft_pureDensity_bipartite, transpose_conjTranspose_mul_self]

/-- Bipartite state expanded in product bases formed by the columns of `UA` and `UB`. -/
def bipartiteBasisState {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dB) ℂ)
    (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ) :
    Fin dA × Fin dB → ℂ :=
  fun p ↦ ∑ i : Fin dA, ∑ j : Fin dB, A i j * UA p.1 i * UB p.2 j

/-- Definitional expansion of `bipartiteBasisState`. -/
theorem bipartiteBasisState_def {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dB) ℂ)
    (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ) :
    bipartiteBasisState A UA UB =
      fun p ↦ ∑ i : Fin dA, ∑ j : Fin dB, A i j * UA p.1 i * UB p.2 j := by rfl

/-- Evaluation lemma for `bipartiteBasisState`. -/
@[simp, grind =]
theorem bipartiteBasisState_apply {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dB) ℂ)
    (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ)
    (p : Fin dA × Fin dB) :
    bipartiteBasisState A UA UB p =
      ∑ i : Fin dA, ∑ j : Fin dB, A i j * UA p.1 i * UB p.2 j := by rfl

private lemma bipartiteBasisState_eq_coeff {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dB) ℂ)
    (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ) :
    bipartiteBasisState A UA UB = fun p ↦ (UA * A * UBᵀ) p.1 p.2 := by
  ext ⟨i', j'⟩
  simp only [bipartiteBasisState_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma unitary_transpose_mul_conjTranspose {m : ℕ}
    (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (U : Matrix (Fin m) (Fin m) ℂ)ᵀ * ((U : Matrix (Fin m) (Fin m) ℂ)ᵀ)ᴴ = 1 := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.2
  ext a b; simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using congr_fun₂ hU b a

/-- Bipartite reduced density matrix on `A` for orthonormal bases `UA`, `UB`:
`ρ^A = UA * (A * Aᴴ) * UAᴴ`. -/
theorem partialTraceRight_pureDensity_bipartite_unitary {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dB) ℂ)
    (UA : Matrix.unitaryGroup (Fin dA) ℂ) (UB : Matrix.unitaryGroup (Fin dB) ℂ) :
    Matrix.partialTraceRight (pureDensity (bipartiteBasisState A UA UB)) =
      (UA : Matrix (Fin dA) (Fin dA) ℂ) * (A * Aᴴ) * (UA : Matrix (Fin dA) (Fin dA) ℂ)ᴴ := by
  let UAm : Matrix (Fin dA) (Fin dA) ℂ := UA
  let UBm : Matrix (Fin dB) (Fin dB) ℂ := UB
  rw [bipartiteBasisState_eq_coeff, partialTraceRight_pureDensity_bipartite,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc UAm * A * UBmᵀ * ((UBmᵀ)ᴴ * (Aᴴ * UAmᴴ))
      = UAm * (A * (UBmᵀ * (UBmᵀ)ᴴ) * Aᴴ) * UAmᴴ := by simp only [Matrix.mul_assoc]
    _ = UAm * (A * Aᴴ) * UAmᴴ := by
        rw [unitary_transpose_mul_conjTranspose UB, Matrix.mul_one, Matrix.mul_assoc]

/-- Bipartite reduced density matrix on `B` for orthonormal bases `UA`, `UB`:
`ρ^B = UB * (Aᵀ * (Aᵀ)ᴴ) * UBᴴ`. -/
theorem partialTraceLeft_pureDensity_bipartite_unitary {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dB) ℂ)
    (UA : Matrix.unitaryGroup (Fin dA) ℂ) (UB : Matrix.unitaryGroup (Fin dB) ℂ) :
    Matrix.partialTraceLeft (pureDensity (bipartiteBasisState A UA UB)) =
      (UB : Matrix (Fin dB) (Fin dB) ℂ) * (Aᵀ * (Aᵀ)ᴴ) * (UB : Matrix (Fin dB) (Fin dB) ℂ)ᴴ := by
  let UAm : Matrix (Fin dA) (Fin dA) ℂ := UA
  let UBm : Matrix (Fin dB) (Fin dB) ℂ := UB
  rw [bipartiteBasisState_eq_coeff, partialTraceLeft_pureDensity_bipartite_eq_transpose]
  have hT : (UAm * A * UBmᵀ)ᵀ = UBm * Aᵀ * UAmᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hT, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc UBm * Aᵀ * UAmᵀ * ((UAmᵀ)ᴴ * ((Aᵀ)ᴴ * UBmᴴ))
      = UBm * (Aᵀ * (UAmᵀ * (UAmᵀ)ᴴ) * (Aᵀ)ᴴ) * UBmᴴ := by simp only [Matrix.mul_assoc]
    _ = UBm * (Aᵀ * (Aᵀ)ᴴ) * UBmᴴ := by
        rw [unitary_transpose_mul_conjTranspose UA, Matrix.mul_one, Matrix.mul_assoc]

/-- Coordinate form of `thm:reduced` for orthonormal basis families `uA`, `uB` on `A`. -/
theorem partialTraceRight_pureDensity_bipartite_orthonormal {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dB) ℂ) (uA : Fin dA → Fin dA → ℂ) (uB : Fin dB → Fin dB → ℂ)
    (huA : IsOrthonormalVecFamily uA) (huB : IsOrthonormalVecFamily uB) :
    (colFamilyMatrix uA)ᴴ * Matrix.partialTraceRight (pureDensity
        (bipartiteBasisState A (colFamilyMatrix uA) (colFamilyMatrix uB))) *
        colFamilyMatrix uA = A * Aᴴ := by
  let UA : Matrix.unitaryGroup (Fin dA) ℂ :=
    ⟨colFamilyMatrix uA, (isOrthonormalVecFamily_iff_mem_unitaryGroup uA).mp huA⟩
  let UB : Matrix.unitaryGroup (Fin dB) ℂ :=
    ⟨colFamilyMatrix uB, (isOrthonormalVecFamily_iff_mem_unitaryGroup uB).mp huB⟩
  have hUAl : (UA : Matrix (Fin dA) (Fin dA) ℂ)ᴴ * (UA : Matrix (Fin dA) (Fin dA) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp UA.2
  change (UA : Matrix (Fin dA) (Fin dA) ℂ)ᴴ * Matrix.partialTraceRight
      (pureDensity (bipartiteBasisState A UA UB)) * (UA : Matrix (Fin dA) (Fin dA) ℂ) = A * Aᴴ
  rw [partialTraceRight_pureDensity_bipartite_unitary A UA UB]
  simp only [← Matrix.mul_assoc]; rw [hUAl, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    hUAl, Matrix.mul_one]

/-- Coordinate form of `thm:reduced` for orthonormal basis families `uA`, `uB` on `B`. -/
theorem partialTraceLeft_pureDensity_bipartite_orthonormal {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dB) ℂ) (uA : Fin dA → Fin dA → ℂ) (uB : Fin dB → Fin dB → ℂ)
    (huA : IsOrthonormalVecFamily uA) (huB : IsOrthonormalVecFamily uB) :
    (colFamilyMatrix uB)ᴴ * Matrix.partialTraceLeft (pureDensity
        (bipartiteBasisState A (colFamilyMatrix uA) (colFamilyMatrix uB))) *
        colFamilyMatrix uB = (Aᴴ * A)ᵀ := by
  let UA : Matrix.unitaryGroup (Fin dA) ℂ :=
    ⟨colFamilyMatrix uA, (isOrthonormalVecFamily_iff_mem_unitaryGroup uA).mp huA⟩
  let UB : Matrix.unitaryGroup (Fin dB) ℂ :=
    ⟨colFamilyMatrix uB, (isOrthonormalVecFamily_iff_mem_unitaryGroup uB).mp huB⟩
  have hUBl : (UB : Matrix (Fin dB) (Fin dB) ℂ)ᴴ * (UB : Matrix (Fin dB) (Fin dB) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp UB.2
  change (UB : Matrix (Fin dB) (Fin dB) ℂ)ᴴ * Matrix.partialTraceLeft
      (pureDensity (bipartiteBasisState A UA UB)) * (UB : Matrix (Fin dB) (Fin dB) ℂ) = (Aᴴ * A)ᵀ
  rw [partialTraceLeft_pureDensity_bipartite_unitary A UA UB]
  simp only [← Matrix.mul_assoc]; rw [hUBl, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    hUBl, Matrix.mul_one, transpose_conjTranspose_mul_self]

/-!
### 2. Tripartite and general `n`-partite reduced density matrices (`thm:reducedTripartite`)
-/

/-- Reshaped `dA × (dB × dC)` coefficient matrix `a_{i, jk}` of a tripartite state. -/
def tripartiteMatA {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ) :
    Matrix (Fin dA) (Fin dB × Fin dC) ℂ := Matrix.of fun i p ↦ ψ i p.1 p.2

/-- Definitional expansion of `tripartiteMatA`. -/
theorem tripartiteMatA_def {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ) :
    tripartiteMatA ψ = Matrix.of fun i p ↦ ψ i p.1 p.2 := by rfl

/-- Entrywise evaluation of `tripartiteMatA`. -/
@[simp, grind =]
theorem tripartiteMatA_apply {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ)
    (i : Fin dA) (p : Fin dB × Fin dC) : tripartiteMatA ψ i p = ψ i p.1 p.2 := by rfl

/-- Reshaped `(dA × dB) × dC` coefficient matrix `a_{ij, k}` of a tripartite state. -/
def tripartiteMatAB {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dC) ℂ := Matrix.of fun p k ↦ ψ p.1 p.2 k

/-- Definitional expansion of `tripartiteMatAB`. -/
theorem tripartiteMatAB_def {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ) :
    tripartiteMatAB ψ = Matrix.of fun p k ↦ ψ p.1 p.2 k := by rfl

/-- Entrywise evaluation of `tripartiteMatAB`. -/
@[simp, grind =]
theorem tripartiteMatAB_apply {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ)
    (p : Fin dA × Fin dB) (k : Fin dC) : tripartiteMatAB ψ p k = ψ p.1 p.2 k := by rfl

/-- Tripartite state packaged as a dependent function on `Fin 3`. -/
def tripartiteVec {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ) :
    (∀ k : Fin 3, Fin (![dA, dB, dC] k)) → ℂ := fun x ↦ ψ (x 0) (x 1) (x 2)

/-- Definitional expansion of `tripartiteVec`. -/
theorem tripartiteVec_def {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ) :
    tripartiteVec ψ = fun x ↦ ψ (x 0) (x 1) (x 2) := by rfl

/-- Entrywise evaluation of `tripartiteVec`. -/
@[simp, grind =]
theorem tripartiteVec_apply {dA dB dC : ℕ} (ψ : Fin dA → Fin dB → Fin dC → ℂ)
    (x : ∀ k : Fin 3, Fin (![dA, dB, dC] k)) : tripartiteVec ψ x = ψ (x 0) (x 1) (x 2) := by rfl

/-- Tripartite reduced density matrix on `A` via `partialTraceRight`: `ρ^A = A * Aᴴ`. -/
theorem partialTraceRight_pureDensity_tripartite_A {dA dB dC : ℕ}
    (ψ : Fin dA → Fin dB → Fin dC → ℂ) :
    Matrix.partialTraceRight
        (pureDensity (fun p : Fin dA × (Fin dB × Fin dC) ↦ ψ p.1 p.2.1 p.2.2)) =
      tripartiteMatA ψ * (tripartiteMatA ψ)ᴴ := by
  ext i l; simp [Matrix.partialTraceRight_apply, Matrix.mul_apply]

private def tripartiteComplZeroEquiv (dA dB dC : ℕ) :
    (∀ j : {j : Fin 3 // j ≠ 0}, Fin (![dA, dB, dC] j.1)) ≃ Fin dB × Fin dC where
  toFun τ := (τ ⟨1, by decide⟩, τ ⟨2, by decide⟩)
  invFun p j := match j with
    | ⟨⟨0, _⟩, hj⟩ => (hj rfl).elim | ⟨⟨1, _⟩, _⟩ => p.1 | ⟨⟨2, _⟩, _⟩ => p.2
  left_inv τ := by funext ⟨j, hj⟩; fin_cases j <;> [exact (hj rfl).elim; rfl; rfl]
  right_inv _ := rfl

/-- Tripartite reduced density matrix on `A` expressed via `Matrix.marginal 0` on `Fin 3`. -/
theorem marginal_zero_pureDensity_tripartite {dA dB dC : ℕ}
    (ψ : Fin dA → Fin dB → Fin dC → ℂ) :
    Matrix.marginal 0 (pureDensity (tripartiteVec ψ)) =
      tripartiteMatA ψ * (tripartiteMatA ψ)ᴴ := by
  ext i l
  have hR (i' l' : Fin dA) : (tripartiteMatA ψ * (tripartiteMatA ψ)ᴴ) i' l' =
      ∑ p : Fin dB × Fin dC, ψ i' p.1 p.2 * star (ψ l' p.1 p.2) := by simp [Matrix.mul_apply]
  rw [Matrix.marginal_apply, ← Equiv.sum_comp (tripartiteComplZeroEquiv dA dB dC).symm, hR i l]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h0 (a : Fin (![dA, dB, dC] 0)) :
      (Matrix.piSplitRight 0 (fun k : Fin 3 ↦ Fin (![dA, dB, dC] k))).symm
        ((tripartiteComplZeroEquiv dA dB dC).symm p, a) 0 = a :=
    Matrix.piSplitRight_symm_apply_self (α := fun k : Fin 3 ↦ Fin (![dA, dB, dC] k)) 0 _ a
  have h1 (a : Fin (![dA, dB, dC] 0)) :
      (Matrix.piSplitRight 0 (fun k : Fin 3 ↦ Fin (![dA, dB, dC] k))).symm
        ((tripartiteComplZeroEquiv dA dB dC).symm p, a) 1 = p.1 := by
    rw [Matrix.piSplitRight_symm_apply_ne (by decide : (1 : Fin 3) ≠ 0)]; rfl
  have h2 (a : Fin (![dA, dB, dC] 0)) :
      (Matrix.piSplitRight 0 (fun k : Fin 3 ↦ Fin (![dA, dB, dC] k))).symm
        ((tripartiteComplZeroEquiv dA dB dC).symm p, a) 2 = p.2 := by
    rw [Matrix.piSplitRight_symm_apply_ne (by decide : (2 : Fin 3) ≠ 0)]; rfl
  simp only [pureDensity_apply, tripartiteVec_apply, h0 i, h1 i, h2 i, h0 l, h1 l, h2 l]

/-- Tripartite reduced density matrix on `AB` via `partialTraceRight`: `ρ^{AB} = B * Bᴴ`. -/
theorem partialTraceRight_pureDensity_tripartite_AB {dA dB dC : ℕ}
    (ψ : Fin dA → Fin dB → Fin dC → ℂ) :
    Matrix.partialTraceRight
        (pureDensity (fun p : (Fin dA × Fin dB) × Fin dC ↦ ψ p.1.1 p.1.2 p.2)) =
      tripartiteMatAB ψ * (tripartiteMatAB ψ)ᴴ := by
  ext p q; simp [Matrix.partialTraceRight_apply, Matrix.mul_apply]

/-- Canonical splitting of `(∀ k : Fin n, Fin (d k))` into `S` and `Sᶜ`. -/
def subsetSplitEquiv {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n)) :
    (∀ k : Fin n, Fin (d k)) ≃
      (∀ j : S, Fin (d j.1)) × (∀ j : ↥(Sᶜ), Fin (d j.1)) where
  toFun x := (fun j ↦ x j.1, fun j ↦ x j.1)
  invFun p k := if hk : k ∈ S then p.1 ⟨k, hk⟩ else p.2 ⟨k, Finset.mem_compl.mpr hk⟩
  left_inv x := by funext k; dsimp only; split_ifs <;> rfl
  right_inv p := by dsimp only; ext j <;> simp [j.2, Finset.mem_compl.mp]

/-- First projection of `subsetSplitEquiv`. -/
@[simp, grind =]
theorem subsetSplitEquiv_apply_fst {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n))
    (x : ∀ k : Fin n, Fin (d k)) (j : S) : (subsetSplitEquiv d S x).1 j = x j.1 := by rfl

/-- Second projection of `subsetSplitEquiv`. -/
@[simp, grind =]
theorem subsetSplitEquiv_apply_snd {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n))
    (x : ∀ k : Fin n, Fin (d k)) (j : ↥(Sᶜ)) : (subsetSplitEquiv d S x).2 j = x j.1 := by rfl

/-- Evaluation of `(subsetSplitEquiv d S).symm` on coordinates in `S`. -/
@[simp, grind =]
theorem subsetSplitEquiv_symm_apply_mem {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n))
    (a : ∀ j : S, Fin (d j.1)) (b : ∀ j : ↥(Sᶜ), Fin (d j.1)) {k : Fin n} (hk : k ∈ S) :
    (subsetSplitEquiv d S).symm (a, b) k = a ⟨k, hk⟩ := by simp [subsetSplitEquiv, hk]

/-- Evaluation of `(subsetSplitEquiv d S).symm` on coordinates in `Sᶜ`. -/
@[simp, grind =]
theorem subsetSplitEquiv_symm_apply_notMem {n : ℕ} (d : Fin n → ℕ) (S : Finset (Fin n))
    (a : ∀ j : S, Fin (d j.1)) (b : ∀ j : ↥(Sᶜ), Fin (d j.1)) {k : Fin n} (hk : k ∉ S) :
    (subsetSplitEquiv d S).symm (a, b) k = b ⟨k, Finset.mem_compl.mpr hk⟩ := by
  simp [subsetSplitEquiv, hk]

/-- Bipartitioned coefficient matrix `M_S` of an `n`-partite state `ψ` across `S` and `Sᶜ`. -/
def subsetMat {n : ℕ} {d : Fin n → ℕ} (S : Finset (Fin n))
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    Matrix (∀ j : S, Fin (d j.1)) (∀ j : ↥(Sᶜ), Fin (d j.1)) ℂ :=
  Matrix.of fun a b ↦ ψ ((subsetSplitEquiv d S).symm (a, b))

/-- Definitional expansion of `subsetMat`. -/
theorem subsetMat_def {n : ℕ} {d : Fin n → ℕ} (S : Finset (Fin n))
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    subsetMat S ψ = Matrix.of fun a b ↦ ψ ((subsetSplitEquiv d S).symm (a, b)) := by rfl

/-- Entrywise evaluation of `subsetMat`. -/
@[simp, grind =]
theorem subsetMat_apply {n : ℕ} {d : Fin n → ℕ} (S : Finset (Fin n))
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ)
    (a : ∀ j : S, Fin (d j.1)) (b : ∀ j : ↥(Sᶜ), Fin (d j.1)) :
    subsetMat S ψ a b = ψ ((subsetSplitEquiv d S).symm (a, b)) := by rfl

/-- Reduced density matrix `ρ_S` obtained by tracing out `Sᶜ`. -/
def subsetReducedDensity {n : ℕ} {d : Fin n → ℕ} (S : Finset (Fin n))
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    Matrix (∀ j : S, Fin (d j.1)) (∀ j : S, Fin (d j.1)) ℂ :=
  Matrix.partialTraceRight (pureDensity (ψ ∘ (subsetSplitEquiv d S).symm))

/-- Definitional expansion of `subsetReducedDensity`. -/
theorem subsetReducedDensity_def {n : ℕ} {d : Fin n → ℕ} (S : Finset (Fin n))
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    subsetReducedDensity S ψ =
      Matrix.partialTraceRight (pureDensity (ψ ∘ (subsetSplitEquiv d S).symm)) := by rfl

/-- Entrywise evaluation of `subsetReducedDensity`. -/
@[simp, grind =]
theorem subsetReducedDensity_apply {n : ℕ} {d : Fin n → ℕ} (S : Finset (Fin n))
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) (a₁ a₂ : ∀ j : S, Fin (d j.1)) :
    subsetReducedDensity S ψ a₁ a₂ =
      ∑ b : (∀ j : ↥(Sᶜ), Fin (d j.1)),
        ψ ((subsetSplitEquiv d S).symm (a₁, b)) *
          star (ψ ((subsetSplitEquiv d S).symm (a₂, b))) := by
  simp [subsetReducedDensity_def, Matrix.partialTraceRight_apply]

/-- General `n`-partite subset reduced density matrix formula: `ρ_S = M_S * M_Sᴴ`. -/
theorem subsetReducedDensity_eq_mul_conjTranspose {n : ℕ} {d : Fin n → ℕ}
    (S : Finset (Fin n)) (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) :
    subsetReducedDensity S ψ = subsetMat S ψ * (subsetMat S ψ)ᴴ := by
  ext a₁ a₂; simp [Matrix.mul_apply]

private def singletonSubsetEquiv {n : ℕ} (d : Fin n → ℕ) (k : Fin n) :
    (∀ j : ({k} : Finset (Fin n)), Fin (d j.1)) ≃ Fin (d k) where
  toFun a := a ⟨k, Finset.mem_singleton_self k⟩
  invFun v j := cast (congrArg (fun idx ↦ Fin (d idx)) (Finset.mem_singleton.mp j.2).symm) v
  left_inv a := by
    funext ⟨j, hj⟩; have hjk : j = k := Finset.mem_singleton.mp hj; subst hjk; rfl
  right_inv _ := rfl

private def singletonComplEquiv {n : ℕ} (d : Fin n → ℕ) (k : Fin n) :
    (∀ j : {j : Fin n // j ≠ k}, Fin (d j.1)) ≃
      (∀ j : ↥(({k} : Finset (Fin n))ᶜ), Fin (d j.1)) where
  toFun τ j := τ ⟨j.1, fun he ↦ (Finset.mem_compl.mp j.2) (Finset.mem_singleton.mpr he)⟩
  invFun b j := b ⟨j.1, Finset.mem_compl.mpr (fun he ↦ j.2 (Finset.mem_singleton.mp he))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Single-site marginal `Matrix.marginal k (pureDensity ψ)` has the same rank as
`subsetReducedDensity {k} ψ`. -/
theorem rank_marginal_eq_rank_subsetReducedDensity {n : ℕ} {d : Fin n → ℕ}
    (ψ : (∀ k : Fin n, Fin (d k)) → ℂ) (k : Fin n) :
    (Matrix.marginal k (pureDensity ψ)).rank = (subsetReducedDensity {k} ψ).rank := by
  have hmat : subsetReducedDensity {k} ψ = (Matrix.marginal k (pureDensity ψ)).submatrix
      (singletonSubsetEquiv d k) (singletonSubsetEquiv d k) := by
    ext a₁ a₂
    simp only [subsetReducedDensity_apply, Matrix.submatrix_apply, Matrix.marginal_apply,
      pureDensity_apply]
    rw [← Equiv.sum_comp (singletonComplEquiv d k)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hsplit (a : ∀ j : ({k} : Finset (Fin n)), Fin (d j.1)) :
        (subsetSplitEquiv d {k}).symm (a, singletonComplEquiv d k τ) =
          (Matrix.piSplitRight k (fun j ↦ Fin (d j))).symm (τ, singletonSubsetEquiv d k a) := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [singletonSubsetEquiv]
      · simp [hj, Finset.mem_singleton, singletonComplEquiv]
    rw [hsplit a₁, hsplit a₂]
  rw [hmat, Matrix.rank_submatrix]

/-! ### 3. Schmidt number equals rank of reduced density matrices -/

private lemma prod_colFamily_conjTranspose_mul_self {n r : ℕ} {d : Fin n → ℕ}
    (T : Finset (Fin n)) (hT : T.Nonempty) (u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ))
    (hu : ∀ k, IsOrthonormalVecFamily (u k)) :
    let V : Matrix (∀ j : T, Fin (d j.1)) (Fin r) ℂ :=
      Matrix.of fun a l ↦ ∏ j : T, u j.1 l (a j)
    Vᴴ * V = 1 := by
  intro V; ext l₁ l₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, star_prod,
    ← Finset.prod_mul_distrib, Matrix.one_apply]
  rw [← Fintype.prod_sum (fun (j : T) (x : Fin (d j.1)) ↦ star (u j.1 l₁ x) * u j.1 l₂ x)]
  have hfac : ∀ j : T,
      (∑ x : Fin (d j.1), star (u j.1 l₁ x) * u j.1 l₂ x) =
        if l₁ = l₂ then (1 : ℂ) else 0 := fun j ↦ by
    simpa [dotProduct] using (isOrthonormalVecFamily_iff _).mp (hu j.1) l₁ l₂
  simp_rw [hfac]
  by_cases hl : l₁ = l₂
  · simp [hl]
  · obtain ⟨j₀, hj₀⟩ := hT; rw [ite_eq_right (fun h ↦ (hl h).elim)]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨j₀, hj₀⟩) rfl

private lemma subsetMat_eq_mul_diagonal_mul_transpose {n r : ℕ} {d : Fin n → ℕ}
    (S : Finset (Fin n)) (ψ : (∀ k : Fin n, Fin (d k)) → ℂ)
    (lam : Fin r → ℝ) (u : ∀ k : Fin n, Fin r → (Fin (d k) → ℂ))
    (hψ : ∀ x, ψ x = ∑ l : Fin r, (lam l : ℂ) * ∏ k : Fin n, u k l (x k)) :
    subsetMat S ψ = (Matrix.of fun a l ↦ ∏ j : S, u j.1 l (a j)) *
        Matrix.diagonal (fun l ↦ (lam l : ℂ)) *
        (Matrix.of fun b l ↦ ∏ j : ↥(Sᶜ), u j.1 l (b j))ᵀ := by
  rw [Matrix.mul_assoc]; ext a b
  have hdiag (l : Fin r) : (Matrix.diagonal (fun l ↦ (lam l : ℂ)) *
      (Matrix.of fun b l ↦ ∏ j : ↥(Sᶜ), u j.1 l (b j))ᵀ) l b =
      (lam l : ℂ) * ∏ j : ↥(Sᶜ), u j.1 l (b j) := by
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [subsetMat_apply, hψ, Matrix.mul_apply, hdiag, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hprod : (∏ k : Fin n, u k l ((subsetSplitEquiv d S).symm (a, b) k)) =
      (∏ j : S, u j.1 l (a j)) * (∏ j : ↥(Sᶜ), u j.1 l (b j)) := by
    rw [← Finset.prod_mul_prod_compl S (fun k ↦ u k l ((subsetSplitEquiv d S).symm (a, b) k)),
      ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sᶜ]
    congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_
    · rw [subsetSplitEquiv_symm_apply_mem d S a b j.2]
    · rw [subsetSplitEquiv_symm_apply_notMem d S a b (Finset.mem_compl.mp j.2)]
  rw [hprod]; ring

/-- For any nonempty proper subsystem `S`, `(subsetMat S ψ).rank = r` whenever `ψ` has a
positive-coefficient Schmidt decomposition of rank `r`. -/
theorem rank_subsetMat_eq_of_hasSchmidtDecompOfRank {n r : ℕ} {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} (hr : HasSchmidtDecompOfRank ψ r)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : (subsetMat S ψ).rank = r := by
  classical
  obtain ⟨lam, u, hlam, hu, hψ⟩ := (hasSchmidtDecompOfRank_iff _ _).mp hr
  let vS : Matrix (∀ j : S, Fin (d j.1)) (Fin r) ℂ :=
    Matrix.of fun a l ↦ ∏ j : S, u j.1 l (a j)
  let vSc : Matrix (∀ j : ↥(Sᶜ), Fin (d j.1)) (Fin r) ℂ :=
    Matrix.of fun b l ↦ ∏ j : ↥(Sᶜ), u j.1 l (b j)
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun l ↦ (lam l : ℂ))
  have hfac : subsetMat S ψ = vS * D * vScᵀ :=
    subsetMat_eq_mul_diagonal_mul_transpose S ψ lam u hψ
  have hvS : vSᴴ * vS = 1 := prod_colFamily_conjTranspose_mul_self S hS u hu
  have hvSc : vScᴴ * vSc = 1 := prod_colFamily_conjTranspose_mul_self Sᶜ hSc u hu
  have hD_rank : D.rank = r := by
    rw [Matrix.rank_diagonal]
    simp [fun l ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt (hlam l))]
  have hle : (subsetMat S ψ).rank ≤ r := by
    rw [hfac]; exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      hD_rank.le)
  have hge : r ≤ (subsetMat S ψ).rank := by
    have hinv : vSᴴ * subsetMat S ψ * (vScᴴ)ᵀ = D := by
      have hScT : vScᵀ * (vScᴴ)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hvSc, Matrix.transpose_one]
      rw [hfac]; simp only [Matrix.mul_assoc]
      rw [hScT, Matrix.mul_one, ← Matrix.mul_assoc, hvS, Matrix.one_mul]
    rw [← hD_rank, ← hinv]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle hge

/-- For any nonempty proper subsystem `S`, `(subsetReducedDensity S ψ).rank = r`. -/
theorem rank_subsetReducedDensity_eq_of_hasSchmidtDecompOfRank {n r : ℕ} {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} (hr : HasSchmidtDecompOfRank ψ r)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    (subsetReducedDensity S ψ).rank = r := by
  rw [subsetReducedDensity_eq_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose]
  exact rank_subsetMat_eq_of_hasSchmidtDecompOfRank hr hS hSc

/-- Uniqueness of positive-coefficient Schmidt rank for `n ≥ 2`. -/
theorem rank_eq_of_hasSchmidtDecompOfRank {n r : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} (hr : HasSchmidtDecompOfRank ψ r) :
    r = schmidtNumber ψ := by
  let S : Finset (Fin n) := {⟨0, by omega⟩}
  have hS : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩
  have hSc : Sᶜ.Nonempty := ⟨⟨1, by omega⟩, by simp [S, Fin.ext_iff]⟩
  have hs : IsSchmidtDecomposable ψ := (isSchmidtDecomposable_iff _).mpr ⟨r, hr⟩
  exact (rank_subsetMat_eq_of_hasSchmidtDecompOfRank hr hS hSc).symm.trans
    (rank_subsetMat_eq_of_hasSchmidtDecompOfRank (hasSchmidtDecompOfRank_schmidtNumber hs) hS hSc)

/-- `(subsetMat S ψ).rank = schmidtNumber ψ` for any nonempty proper subset `S`. -/
theorem rank_subsetMat_eq_schmidtNumber {n : ℕ} {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} (hs : IsSchmidtDecomposable ψ)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    (subsetMat S ψ).rank = schmidtNumber ψ :=
  rank_subsetMat_eq_of_hasSchmidtDecompOfRank (hasSchmidtDecompOfRank_schmidtNumber hs) hS hSc

/-- `(subsetReducedDensity S ψ).rank = schmidtNumber ψ` for any nonempty proper subset `S`. -/
theorem rank_subsetReducedDensity_eq_schmidtNumber {n : ℕ} {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} (hs : IsSchmidtDecomposable ψ)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    (subsetReducedDensity S ψ).rank = schmidtNumber ψ :=
  rank_subsetReducedDensity_eq_of_hasSchmidtDecompOfRank
    (hasSchmidtDecompOfRank_schmidtNumber hs) hS hSc

/-- For `n ≥ 2` and `IsSchmidtDecomposable ψ`, `(Matrix.marginal k (pureDensity ψ)).rank`
equals `schmidtNumber ψ`. -/
theorem rank_marginal_eq_schmidtNumber {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    {ψ : (∀ k : Fin n, Fin (d k)) → ℂ} (hs : IsSchmidtDecomposable ψ) (k : Fin n) :
    (Matrix.marginal k (pureDensity ψ)).rank = schmidtNumber ψ := by
  have hS : ({k} : Finset (Fin n)).Nonempty := Finset.singleton_nonempty k
  have hSc : ({k} : Finset (Fin n))ᶜ.Nonempty := by
    by_cases hk : k.1 = 0
    · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff, hk]⟩
    · exact ⟨⟨0, by omega⟩, by simp [Fin.ext_iff, Ne.symm hk]⟩
  rw [rank_marginal_eq_rank_subsetReducedDensity]
  exact rank_subsetReducedDensity_eq_schmidtNumber hs hS hSc

private def finOneEquiv (d : Fin 1 → ℕ) : (∀ k : Fin 1, Fin (d k)) ≃ Fin (d 0) where
  toFun f := f 0
  invFun i m := cast (congrArg (fun idx ↦ Fin (d idx)) (Subsingleton.elim 0 m)) i
  left_inv f := by funext m; cases Subsingleton.elim m 0; rfl
  right_inv _ := rfl

/-- Every nonzero 1-partite state admits a rank-1 Schmidt decomposition. -/
theorem hasSchmidtDecompOfRank_one_of_ne_zero {d : Fin 1 → ℕ}
    {ψ : (∀ k : Fin 1, Fin (d k)) → ℂ} (hψ : ψ ≠ 0) : HasSchmidtDecompOfRank ψ 1 := by
  have hnorm_pos : 0 < stateNormSq ψ := by
    obtain ⟨x₀, hx₀⟩ : ∃ x, ψ x ≠ 0 := by by_contra h; push Not at h; exact hψ (funext h)
    rw [stateNormSq_apply]
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hx₀))
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖ψ x‖) (Finset.mem_univ x₀))
  let c : ℝ := Real.sqrt (stateNormSq ψ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hnorm_pos
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  let e := finOneEquiv d
  let u : ∀ k : Fin 1, Fin 1 → (Fin (d k) → ℂ) := fun k _ i ↦
    (c : ℂ)⁻¹ * ψ (e.symm (cast (congrArg (fun idx ↦ Fin (d idx)) (Subsingleton.elim k 0)) i))
  refine (hasSchmidtDecompOfRank_iff _ _).mpr ⟨fun _ ↦ c, u, fun _ ↦ hc_pos, fun k ↦ ?_,
    fun x ↦ ?_⟩
  · have hk : k = 0 := Subsingleton.elim k 0
    subst hk; rw [isOrthonormalVecFamily_iff]; intro a b
    cases Subsingleton.elim a 0; cases Subsingleton.elim b 0
    simp only [↓reduceIte, dotProduct, Pi.star_apply, u, cast_eq, star_mul']
    have hcstar : star ((c : ℂ)⁻¹) = (c : ℂ)⁻¹ := by
      rw [RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
    have hnorm : (∑ x, star (ψ x) * ψ x) = (c : ℂ) * (c : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hnorm_pos), stateNormSq_apply,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hsum : (∑ i : Fin (d 0), star ((c : ℂ)⁻¹) * star (ψ (e.symm i)) *
        ((c : ℂ)⁻¹ * ψ (e.symm i))) = ((c : ℂ)⁻¹ * (c : ℂ)⁻¹) * ((c : ℂ) * (c : ℂ)) := by
      rw [← hnorm, ← Equiv.sum_comp e.symm (fun x ↦ star (ψ x) * ψ x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hcstar]; ring
    rw [hsum, show ((c : ℂ)⁻¹ * (c : ℂ)⁻¹) * ((c : ℂ) * (c : ℂ)) =
      ((c : ℂ)⁻¹ * (c : ℂ)) * ((c : ℂ)⁻¹ * (c : ℂ)) by ring, inv_mul_cancel₀ hc_ne, mul_one]
  · have hx : e.symm (x 0) = x := e.left_inv x
    simp [u, hx, mul_inv_cancel_left₀ hc_ne]

/-- Every nonzero 1-partite state has `schmidtNumber ψ = 1`. -/
theorem schmidtNumber_eq_one_of_ne_zero {d : Fin 1 → ℕ}
    {ψ : (∀ k : Fin 1, Fin (d k)) → ℂ} (hψ : ψ ≠ 0) : schmidtNumber ψ = 1 := by
  have hr1 := hasSchmidtDecompOfRank_one_of_ne_zero hψ
  have hle := schmidtNumber_le_of_hasSchmidtDecompOfRank hr1
  have hpos := schmidtNumber_pos_of_ne_zero ((isSchmidtDecomposable_iff _).mpr ⟨1, hr1⟩) hψ
  omega

/-- Every nonzero finite-dimensional state vector has rank-1 pure density matrix. -/
theorem rank_pureDensity_eq_one_of_ne_zero {α : Type*} [Fintype α]
    {ψ : α → ℂ} (hψ : ψ ≠ 0) : (pureDensity ψ).rank = 1 := by
  classical
  have hle : (pureDensity ψ).rank ≤ 1 := by
    rw [pureDensity_def]; exact Matrix.rank_vecMulVec_le ψ (star ψ)
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by by_contra h; push Not at h; exact hψ (funext h)
  let e : Fin 1 ↪ α := ⟨fun _ ↦ x, fun a b _ ↦ Subsingleton.elim a b⟩
  have hge : 1 ≤ (pureDensity ψ).rank := by
    refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨e, e, ?_⟩
    rw [Matrix.det_fin_one]; change pureDensity ψ x x ≠ 0; simp [hx]
  exact le_antisymm hle hge

/-- A normalized state has rank-1 pure density matrix. -/
theorem rank_pureDensity_eq_one_of_isNormalizedVec {α : Type*} [Fintype α]
    {ψ : α → ℂ} (hnorm : IsNormalizedVec ψ) : (pureDensity ψ).rank = 1 :=
  rank_pureDensity_eq_one_of_ne_zero fun h0 ↦ by
    rw [isNormalizedVec_iff, stateNormSq_apply, h0] at hnorm; simp at hnorm

/-- `n = 1` Schmidt number of a normalized state equals `1`. -/
theorem schmidtNumber_eq_one_of_isNormalizedVec {d : Fin 1 → ℕ}
    {ψ : (∀ k : Fin 1, Fin (d k)) → ℂ} (hnorm : IsNormalizedVec ψ) : schmidtNumber ψ = 1 :=
  schmidtNumber_eq_one_of_ne_zero fun h0 ↦ by
    rw [isNormalizedVec_iff, stateNormSq_apply, h0] at hnorm; simp at hnorm

/-- For `n = 1` and a normalized state `ψ`, `(pureDensity ψ).rank = schmidtNumber ψ`. -/
theorem rank_pureDensity_eq_schmidtNumber_fin_one {d : Fin 1 → ℕ}
    {ψ : (∀ k : Fin 1, Fin (d k)) → ℂ} (hnorm : IsNormalizedVec ψ) :
    (pureDensity ψ).rank = schmidtNumber ψ := by
  rw [rank_pureDensity_eq_one_of_isNormalizedVec hnorm,
    schmidtNumber_eq_one_of_isNormalizedVec hnorm]

/-! ### 4. Schmidt number inequality for linear combinations -/

private lemma schmidtNumber_fin_one_eq_ite {d : Fin 1 → ℕ}
    (ψ : (∀ k : Fin 1, Fin (d k)) → ℂ) : schmidtNumber ψ = if ψ = 0 then 0 else 1 := by
  classical
  by_cases hψ : ψ = 0
  · subst hψ; simp only [↓reduceIte]
    have hr0 : HasSchmidtDecompOfRank (0 : (∀ k : Fin 1, Fin (d k)) → ℂ) 0 :=
      (hasSchmidtDecompOfRank_iff _ _).mpr ⟨Fin.elim0, fun _ ↦ Fin.elim0,
        fun l ↦ Fin.elim0 l, fun _ ↦ (isOrthonormalVecFamily_iff _).mpr (fun a ↦ Fin.elim0 a),
        fun _ ↦ by simp⟩
    exact Nat.eq_zero_of_le_zero (schmidtNumber_le_of_hasSchmidtDecompOfRank hr0)
  · simp [hψ, schmidtNumber_eq_one_of_ne_zero hψ]

/-- Subadditivity bound on Schmidt numbers for `ψ = α • φ + β • γ` (`α ≠ 0`, `β ≠ 0`):
`schmidtNumber φ ≤ schmidtNumber ψ + schmidtNumber γ`. -/
theorem schmidtNumber_le_add_of_linear_comb {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    {ψ φ γ : (∀ k : Fin n, Fin (d k)) → ℂ} {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hlin : ∀ x, ψ x = α * φ x + β * γ x)
    (hψ : IsSchmidtDecomposable ψ) (hφ : IsSchmidtDecomposable φ)
    (hγ : IsSchmidtDecomposable γ) :
    schmidtNumber φ ≤ schmidtNumber ψ + schmidtNumber γ := by
  by_cases hn1 : n = 1
  · subst hn1
    have himp : ¬ (φ ≠ 0 ∧ γ = 0 ∧ ψ = 0) := by
      rintro ⟨h1, rfl, rfl⟩; apply h1; ext x
      have hx := hlin x; simp only [Pi.zero_apply, mul_zero, add_zero] at hx
      exact (mul_eq_zero.mp hx.symm).resolve_left hα
    rw [schmidtNumber_fin_one_eq_ite φ, schmidtNumber_fin_one_eq_ite ψ,
      schmidtNumber_fin_one_eq_ite γ]
    by_cases hφ0 : φ = 0 <;> by_cases hγ0 : γ = 0 <;> by_cases hψ0 : ψ = 0
    all_goals try (simp [hφ0, hγ0, hψ0]; done)
    exact absurd ⟨hφ0, hγ0, hψ0⟩ himp
  · have hn2 : 2 ≤ n := by omega
    let S : Finset (Fin n) := {⟨0, by omega⟩}
    have hS : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_singleton_self _⟩
    have hSc : Sᶜ.Nonempty := ⟨⟨1, by omega⟩, by simp [S, Fin.ext_iff]⟩
    have hmat_φ : subsetMat S φ = α⁻¹ • (subsetMat S ψ + (-β) • subsetMat S γ) := by
      ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, subsetMat_apply, smul_eq_mul, hlin]
      field_simp [hα]; ring
    rw [← rank_subsetMat_eq_schmidtNumber hφ hS hSc, ← rank_subsetMat_eq_schmidtNumber hψ hS hSc,
      ← rank_subsetMat_eq_schmidtNumber hγ hS hSc, hmat_φ,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hα)),
      ← Matrix.rank_smul_of_mem_nonZeroDivisors (subsetMat S γ)
        (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr hβ))]
    exact Matrix.rank_add_le _ _

/-- Symmetric subadditivity bound: `schmidtNumber γ ≤ schmidtNumber ψ + schmidtNumber φ`. -/
theorem schmidtNumber_le_add_of_linear_comb_right {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    {ψ φ γ : (∀ k : Fin n, Fin (d k)) → ℂ} {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hlin : ∀ x, ψ x = α * φ x + β * γ x)
    (hψ : IsSchmidtDecomposable ψ) (hφ : IsSchmidtDecomposable φ)
    (hγ : IsSchmidtDecomposable γ) :
    schmidtNumber γ ≤ schmidtNumber ψ + schmidtNumber φ :=
  schmidtNumber_le_add_of_linear_comb hn hβ hα
    (fun x ↦ by rw [hlin x, add_comm]) hψ hγ hφ

/-- Schmidt-number lower bound for a linear combination `ψ = α • φ + β • γ` (`α ≠ 0`, `β ≠ 0`):
`|(schmidtNumber φ : ℤ) - (schmidtNumber γ : ℤ)| ≤ (schmidtNumber ψ : ℤ)`. -/
theorem schmidtNumber_linear_comb_ge_abs_sub {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    {ψ φ γ : (∀ k : Fin n, Fin (d k)) → ℂ} {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hlin : ∀ x, ψ x = α * φ x + β * γ x)
    (hψ : IsSchmidtDecomposable ψ) (hφ : IsSchmidtDecomposable φ)
    (hγ : IsSchmidtDecomposable γ) :
    (schmidtNumber ψ : ℤ) ≥ |(schmidtNumber φ : ℤ) - (schmidtNumber γ : ℤ)| := by
  have h1 := schmidtNumber_le_add_of_linear_comb hn hα hβ hlin hψ hφ hγ
  have h2 := schmidtNumber_le_add_of_linear_comb_right hn hα hβ hlin hψ hφ hγ
  rw [ge_iff_le, abs_sub_le_iff]; omega

/-! ### 5. The `|W⟩` state observation -/

/-- Computational basis product state `|a⟩` on `∀ k : Fin n, Fin (d k)`. -/
def compKet {n : ℕ} {d : Fin n → ℕ} (a : ∀ k : Fin n, Fin (d k)) :
    (∀ k : Fin n, Fin (d k)) → ℂ := fun x ↦ if x = a then 1 else 0

/-- Definitional expansion of `compKet`. -/
theorem compKet_def {n : ℕ} {d : Fin n → ℕ} (a : ∀ k : Fin n, Fin (d k)) :
    compKet a = fun x ↦ if x = a then 1 else 0 := by rfl

/-- Entrywise evaluation of `compKet`. -/
@[simp, grind =]
theorem compKet_apply {n : ℕ} {d : Fin n → ℕ} (a x : ∀ k : Fin n, Fin (d k)) :
    compKet a x = if x = a then 1 else 0 := by rfl

/-- Every computational basis product state `compKet a` is normalized. -/
theorem isNormalizedVec_compKet {n : ℕ} {d : Fin n → ℕ} (a : ∀ k : Fin n, Fin (d k)) :
    IsNormalizedVec (compKet a) := by
  classical
  rw [isNormalizedVec_iff, stateNormSq_apply, Finset.sum_eq_single a] <;> simp_all

/-- Every computational basis product state `compKet a` has a rank-1 Schmidt decomposition. -/
theorem hasSchmidtDecompOfRank_compKet {n : ℕ} {d : Fin n → ℕ}
    (a : ∀ k : Fin n, Fin (d k)) : HasSchmidtDecompOfRank (compKet a) 1 := by
  refine (hasSchmidtDecompOfRank_iff _ _).mpr
    ⟨fun _ ↦ 1, fun k _ i ↦ if i = a k then 1 else 0, fun _ ↦ one_pos, fun k ↦ ?_,
      fun x ↦ ?_⟩
  · rw [isOrthonormalVecFamily_iff]; intro i j
    cases Subsingleton.elim i 0; cases Subsingleton.elim j 0
    simp only [↓reduceIte, dotProduct]; rw [Finset.sum_eq_single (a k)] <;> simp_all
  · by_cases hx : x = a
    · subst hx; simp
    · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx
      simp only [compKet_apply, ite_eq_right (fun h ↦ (hx h).elim), Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Complex.ofReal_one, one_mul]
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])).symm

/-- Every computational basis product state `compKet a` is Schmidt decomposable. -/
theorem isSchmidtDecomposable_compKet {n : ℕ} {d : Fin n → ℕ}
    (a : ∀ k : Fin n, Fin (d k)) : IsSchmidtDecomposable (compKet a) :=
  (isSchmidtDecomposable_iff _).mpr ⟨1, hasSchmidtDecompOfRank_compKet a⟩

/-- Every computational basis product state `compKet a` has Schmidt number `1`. -/
theorem schmidtNumber_compKet {n : ℕ} {d : Fin n → ℕ}
    (a : ∀ k : Fin n, Fin (d k)) : schmidtNumber (compKet a) = 1 := by
  have hle := schmidtNumber_le_of_hasSchmidtDecompOfRank (hasSchmidtDecompOfRank_compKet a)
  have hpos := schmidtNumber_pos_of_isNormalizedVec (isSchmidtDecomposable_compKet a)
    (isNormalizedVec_compKet a)
  omega

/-- The three-qubit computational basis state `|001⟩`. -/
def ket001 : (Fin 3 → Fin 2) → ℂ := compKet ![0, 0, 1]

/-- Entrywise evaluation of `ket001`. -/
@[simp, grind =]
theorem ket001_apply (x : Fin 3 → Fin 2) :
    ket001 x = if x = ![0, 0, 1] then 1 else 0 := by rfl

/-- The three-qubit computational basis state `|010⟩`. -/
def ket010 : (Fin 3 → Fin 2) → ℂ := compKet ![0, 1, 0]

/-- Entrywise evaluation of `ket010`. -/
@[simp, grind =]
theorem ket010_apply (x : Fin 3 → Fin 2) :
    ket010 x = if x = ![0, 1, 0] then 1 else 0 := by rfl

/-- The three-qubit computational basis state `|100⟩`. -/
def ket100 : (Fin 3 → Fin 2) → ℂ := compKet ![1, 0, 0]

/-- Entrywise evaluation of `ket100`. -/
@[simp, grind =]
theorem ket100_apply (x : Fin 3 → Fin 2) :
    ket100 x = if x = ![1, 0, 0] then 1 else 0 := by rfl

/-- `|001⟩` is Schmidt decomposable. -/
theorem isSchmidtDecomposable_ket001 : IsSchmidtDecomposable ket001 :=
  isSchmidtDecomposable_compKet _

/-- `|010⟩` is Schmidt decomposable. -/
theorem isSchmidtDecomposable_ket010 : IsSchmidtDecomposable ket010 :=
  isSchmidtDecomposable_compKet _

/-- `|100⟩` is Schmidt decomposable. -/
theorem isSchmidtDecomposable_ket100 : IsSchmidtDecomposable ket100 :=
  isSchmidtDecomposable_compKet _

/-- `|001⟩` has Schmidt number `1`. -/
theorem schmidtNumber_ket001 : schmidtNumber ket001 = 1 := schmidtNumber_compKet _

/-- `|010⟩` has Schmidt number `1`. -/
theorem schmidtNumber_ket010 : schmidtNumber ket010 = 1 := schmidtNumber_compKet _

/-- `|100⟩` has Schmidt number `1`. -/
theorem schmidtNumber_ket100 : schmidtNumber ket100 = 1 := schmidtNumber_compKet _

/-- The three-qubit `|W⟩` state `(|001⟩ + |010⟩ + |100⟩) / √3`. -/
noncomputable def wState : (Fin 3 → Fin 2) → ℂ :=
  fun x ↦ ((Real.sqrt 3 : ℂ)⁻¹) * (ket001 x + ket010 x + ket100 x)

/-- Definitional expansion of `wState`. -/
theorem wState_def :
    wState = fun x ↦ ((Real.sqrt 3 : ℂ)⁻¹) * (ket001 x + ket010 x + ket100 x) := by rfl

/-- Entrywise evaluation of `wState`. -/
@[simp, grind =]
theorem wState_apply (x : Fin 3 → Fin 2) :
    wState x = ((Real.sqrt 3 : ℂ)⁻¹) * (ket001 x + ket010 x + ket100 x) := by rfl

private lemma wState_eval_bits (a b c : Fin 2) :
    wState ![a, b, c] =
      if (a = 0 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0)
      then (Real.sqrt 3 : ℂ)⁻¹ else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [wState_apply, ket001_apply, ket010_apply, ket100_apply, funext_iff, Fin.forall_fin_succ]

private lemma sum_fin3_bits (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ x : Fin 3 → Fin 2, f x) = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f ![a, b, c] := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun x ↦ (x 0, x 1, x 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun x ↦ by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e f]; simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]

/-- The `|W⟩` state is normalized (`stateNormSq wState = 1`). -/
theorem isNormalizedVec_wState : IsNormalizedVec wState := by
  rw [isNormalizedVec_iff, stateNormSq_apply, sum_fin3_bits]
  simp only [Fin.sum_univ_two, Fin.isValue, wState_eval_bits]
  simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

private lemma inv_sqrt3_sq : ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = (1 / 3 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Single-site reduced density matrix of `|W⟩⟨W|` on the first qubit is `diag(2/3, 1/3)`. -/
theorem marginal_zero_pureDensity_wState :
    Matrix.marginal 0 (pureDensity wState) =
      Matrix.of ![![(2 / 3 : ℂ), 0], ![0, (1 / 3 : ℂ)]] := by
  let e : (Fin 2 × Fin 2) ≃ (∀ j : {j : Fin 3 // j ≠ 0}, Fin 2) :=
    { toFun := fun p j ↦ match j with
        | ⟨⟨0, _⟩, hj⟩ => (hj rfl).elim | ⟨⟨1, _⟩, _⟩ => p.1 | ⟨⟨2, _⟩, _⟩ => p.2
      invFun := fun τ ↦ (τ ⟨1, by decide⟩, τ ⟨2, by decide⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun τ ↦ by funext ⟨j, hj⟩; fin_cases j <;> [exact (hj rfl).elim; rfl; rfl] }
  have hrow (a b : Fin 2) : Matrix.marginal 0 (pureDensity wState) a b =
      ∑ j : Fin 2, ∑ k : Fin 2, wState ![a, j, k] * star (wState ![b, j, k]) := by
    rw [Matrix.marginal_apply, ← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hvec (x : Fin 2) :
        (Matrix.piSplitRight 0 (fun _ : Fin 3 ↦ Fin 2)).symm (e (j, k), x) = ![x, j, k] := by
      funext idx; fin_cases idx <;> simp [e]
    simp [pureDensity_apply, hvec]
  ext a b; rw [hrow a b]
  fin_cases a <;> fin_cases b <;>
    simp [-wState_apply, Fin.sum_univ_two, wState_eval_bits, inv_sqrt3_sq]; norm_num

private lemma rank_diagonal_fin_two_le_one (w : Fin 2 → ℂ) (hw : w 0 = 0 ∨ w 1 = 0) :
    (Matrix.diagonal w).rank ≤ 1 := by
  rcases hw with h0 | h1
  · rw [show Matrix.diagonal w = Matrix.vecMulVec ![0, 1] ![0, w 1] from by
      ext a b; fin_cases a <;> fin_cases b <;> simp [h0, Matrix.vecMulVec_apply]]
    exact Matrix.rank_vecMulVec_le _ _
  · rw [show Matrix.diagonal w = Matrix.vecMulVec ![1, 0] ![w 0, 0] from by
      ext a b; fin_cases a <;> fin_cases b <;> simp [h1, Matrix.vecMulVec_apply]]
    exact Matrix.rank_vecMulVec_le _ _

/-- The `|W⟩` state is NOT Schmidt decomposable, proving that linear combinations of Schmidt
decomposable multipartite states need not be Schmidt decomposable. -/
theorem not_isSchmidtDecomposable_wState : ¬ IsSchmidtDecomposable wState := by
  intro hs
  have hr2 : schmidtNumber wState = 2 := by
    rw [← rank_marginal_eq_schmidtNumber (by decide : 2 ≤ 3) hs 0,
      marginal_zero_pureDensity_wState]
    exact Matrix.rank_of_det_ne_zero (by rw [Matrix.det_fin_two]; norm_num)
  obtain ⟨lam, u, hlam, hu, hw⟩ :=
    (hasSchmidtDecompOfRank_iff _ _).mp (hr2 ▸ hasSchmidtDecompOfRank_schmidtNumber hs)
  let U0 := colFamilyMatrix (u 0); let U1 := colFamilyMatrix (u 1)
  let Sl (c : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ wState ![a, b, c]
  have hU0 : U0ᴴ * U0 = 1 := (isOrthonormalVecFamily_iff_conjTranspose_mul_self (u 0)).mp (hu 0)
  have hU1 : U1ᴴ * U1 = 1 := (isOrthonormalVecFamily_iff_conjTranspose_mul_self (u 1)).mp (hu 1)
  have hslice_eq (c : Fin 2) :
      Sl c = U0 * Matrix.diagonal (fun l ↦ (lam l : ℂ) * u 2 l c) * U1ᵀ := by
    rw [Matrix.mul_assoc]; ext a b
    have hdiag (l : Fin 2) : (Matrix.diagonal (fun l ↦ (lam l : ℂ) * u 2 l c) * U1ᵀ) l b =
        (lam l : ℂ) * u 2 l c * U1 b l := by simp [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Sl, Matrix.of_apply, hw, Fin.prod_univ_three, Matrix.mul_apply, hdiag, U0, U1,
      colFamilyMatrix_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hidx : ![a, b, c] 0 = a ∧ ![a, b, c] 1 = b ∧ ![a, b, c] 2 = c := ⟨rfl, rfl, rfl⟩
    rw [hidx.1, hidx.2.1, hidx.2.2]; ring
  have hdiag_rank (c : Fin 2) :
      (Matrix.diagonal (fun l ↦ (lam l : ℂ) * u 2 l c)).rank ≤ (Sl c).rank := by
    have hconj : U0ᴴ * Sl c * (U1ᴴ)ᵀ = Matrix.diagonal (fun l ↦ (lam l : ℂ) * u 2 l c) := by
      have hU1T : U1ᵀ * (U1ᴴ)ᵀ = 1 := by rw [← Matrix.transpose_mul, hU1, Matrix.transpose_one]
      rw [hslice_eq c]; simp only [Matrix.mul_assoc]
      rw [hU1T, Matrix.mul_one, ← Matrix.mul_assoc, hU0, Matrix.one_mul]
    rw [← hconj]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hslice1_rank : (Sl 1).rank ≤ 1 := by
    rw [show Sl 1 = Matrix.vecMulVec ![(Real.sqrt 3 : ℂ)⁻¹, 0] ![1, 0] from by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [Sl, -wState_apply, wState_eval_bits, Matrix.vecMulVec_apply]]
    exact Matrix.rank_vecMulVec_le _ _
  have h1_zero : u 2 0 1 = 0 ∨ u 2 1 1 = 0 := by
    classical
    by_contra hne; push Not at hne
    have hfull : (Matrix.diagonal (fun l ↦ (lam l : ℂ) * u 2 l 1)).rank = 2 := by
      rw [Matrix.rank_diagonal]
      have hnz : ∀ l : Fin 2, (lam l : ℂ) * u 2 l 1 ≠ 0 := fun l ↦ by
        fin_cases l <;> exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hlam _)))
          (by first | exact hne.1 | exact hne.2)
      simp [hnz]
    have hle := (hdiag_rank 1).trans hslice1_rank; omega
  have hu2 (i j : Fin 2) : star (u 2 i 0) * u 2 j 0 + star (u 2 i 1) * u 2 j 1 =
      if i = j then 1 else 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using (isOrthonormalVecFamily_iff _).mp (hu 2) i j
  have h0_zero : u 2 0 0 = 0 ∨ u 2 1 0 = 0 := by
    have h01' := hu2 0 1; have h00' := hu2 0 0; have h11' := hu2 1 1
    simp only [Fin.reduceEq, ↓reduceIte] at h01' h00' h11'
    rcases h1_zero with h01 | h11
    · rw [h01, star_zero, zero_mul, add_zero] at h01' h00'
      have h00 : u 2 0 0 ≠ 0 := fun h ↦ by rw [h, mul_zero] at h00'; exact zero_ne_one h00'
      exact (mul_eq_zero.mp h01').imp (fun hs ↦ absurd (star_eq_zero.mp hs) h00) id
    · rw [h11, mul_zero, add_zero] at h01' h11'
      have h10 : u 2 1 0 ≠ 0 := fun h ↦ by rw [h, mul_zero] at h11'; exact zero_ne_one h11'
      exact (mul_eq_zero.mp h01').elim (fun hs ↦ Or.inl (star_eq_zero.mp hs))
        (fun h ↦ absurd h h10)
  have hslice0_le : (Sl 0).rank ≤ 1 := by
    rw [hslice_eq 0]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    exact rank_diagonal_fin_two_le_one _ (by simpa [mul_eq_zero] using h0_zero.imp Or.inr Or.inr)
  have hslice0_rank : (Sl 0).rank = 2 := by
    refine Matrix.rank_of_det_ne_zero ?_
    rw [show Sl 0 = Matrix.of ![![0, (Real.sqrt 3 : ℂ)⁻¹], ![(Real.sqrt 3 : ℂ)⁻¹, 0]] from by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Sl, -wState_apply, wState_eval_bits],
      Matrix.det_fin_two]
    simp [inv_sqrt3_sq]
  omega

end Papers.arxiv_2411_02473
