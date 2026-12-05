module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.SymmetricPair
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Filtration
public import TauCeti.LinearAlgebra.CliffordAlgebra.Quadratic.Lie.Representation
public import TauCeti.RepresentationTheory.Spin.Structure

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Lie.Weights.Central
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic

/-!
# Grassmannian Symmetric Pair, Clifford Algebra, and Enveloping Homomorphism

This module formalizes the Grassmannian symmetric pair
`(𝔤𝔩ₙ(ℂ), 𝔤𝔩ₖ(ℂ) ⊕ 𝔤𝔩ₙ₋ₖ(ℂ))`, the nondegenerate trace form and Clifford algebra
`Cl(𝔭)` on its isotropy complement `𝔭`, the Fock spin module `S = ⋀ 𝔭⁺`, the universal
enveloping algebra homomorphism `α : U(𝔨) → Cl(𝔭)`, and the identification
`Cl(𝔭)^𝔨 ≃ₐ[ℂ] End_𝔨(S)`. The multiplicity-free decomposition of `S` under `𝔨` lives in
`Papers/arxiv_2411_11663/SpinDecomposition.lean`.

## Main declarations

- `Papers.arxiv_2411_11663.grassmannParityMatrix`,
  `Papers.arxiv_2411_11663.grassmannInvolution`,
  `Papers.arxiv_2411_11663.leviSubalgebra`,
  `Papers.arxiv_2411_11663.isotropySubspace`,
  `Papers.arxiv_2411_11663.isSymmetricDecomposition_grassmann`,
  `Papers.arxiv_2411_11663.leviEquivProd`.
- `Papers.arxiv_2411_11663.isotropyBilinForm`,
  `Papers.arxiv_2411_11663.isotropyQuadraticForm`,
  `Papers.arxiv_2411_11663.grassmannPolarization`,
  `Papers.arxiv_2411_11663.SpinModule`,
  `Papers.arxiv_2411_11663.spinModuleEquivExterior`,
  `Papers.arxiv_2411_11663.cliffordEquivEndSpin`.
- `Papers.arxiv_2411_11663.alphaLie`,
  `Papers.arxiv_2411_11663.alphaAlg`,
  `Papers.arxiv_2411_11663.alphaLie_eq_quarter_sum_mul_dualBasis`,
  `Papers.arxiv_2411_11663.alphaAlg_mem_filtration_two_mul`,
  `Papers.arxiv_2411_11663.cliffordInvariants`,
  `Papers.arxiv_2411_11663.spinLieEnd`,
  `Papers.arxiv_2411_11663.cliffordInvariantsEquivEnd`.

## Source correspondence

- `arXiv:2411.11663v1`, Section 1 (symmetric pair, Clifford filtration, and `(1.2)` /
  `\eqref{alpha}`, lines 574–593) and Section 2 (`\label{s:prelims}`, spin module `S = ⋀ 𝔭⁺` and
  `Cl(𝔭)^𝔨 = End_𝔨(S)`, lines 677–695).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11663

open Matrix Module CliffordAlgebra
open scoped DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Grassmannian symmetric pair `𝔤𝔩ₙ(ℂ) = 𝔨 ⊕ 𝔭` -/

/-- The diagonal parity matrix `diag(I_k, -I_{n-k})` defining the Grassmannian symmetric pair. -/
def grassmannParityMatrix (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < k then (1 : ℂ) else -1

/-- Unfolds `grassmannParityMatrix`. -/
theorem grassmannParityMatrix_def (n k : ℕ) :
    grassmannParityMatrix n k =
      Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < k then (1 : ℂ) else -1 := (rfl)

/-- Diagonal entry of `grassmannParityMatrix`. -/
@[simp, grind =] theorem grassmannParityMatrix_apply_same (n k : ℕ) (i : Fin n) :
    grassmannParityMatrix n k i i = if (i : ℕ) < k then (1 : ℂ) else -1 := by
  simp [grassmannParityMatrix]

/-- Off-diagonal entry of `grassmannParityMatrix`. -/
@[simp, grind =] theorem grassmannParityMatrix_apply_of_ne (n k : ℕ) {i j : Fin n} (h : i ≠ j) :
    grassmannParityMatrix n k i j = 0 := by simp [grassmannParityMatrix, h]

/-- The Grassmannian parity matrix squares to `1`. -/
@[simp, grind =] theorem grassmannParityMatrix_mul_self (n k : ℕ) :
    grassmannParityMatrix n k * grassmannParityMatrix n k = 1 := by
  rw [grassmannParityMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_); split_ifs <;> ring

private theorem grassmannParityMatrix_conj_involutive (n k : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    grassmannParityMatrix n k * (grassmannParityMatrix n k * X * grassmannParityMatrix n k) *
      grassmannParityMatrix n k = X := by
  simp only [mul_assoc]
  rw [grassmannParityMatrix_mul_self, mul_one, ← mul_assoc, grassmannParityMatrix_mul_self, one_mul]

private def grassmannInvolutionAlgEquiv (n k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := grassmannParityMatrix n k * X * grassmannParityMatrix n k
  invFun X := grassmannParityMatrix n k * X * grassmannParityMatrix n k
  left_inv := grassmannParityMatrix_conj_involutive n k
  right_inv := grassmannParityMatrix_conj_involutive n k
  map_mul' X Y := by
    calc grassmannParityMatrix n k * (X * Y) * grassmannParityMatrix n k
        = grassmannParityMatrix n k * X *
            (grassmannParityMatrix n k * grassmannParityMatrix n k) * Y *
            grassmannParityMatrix n k := by
          rw [grassmannParityMatrix_mul_self, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  map_add' X Y := by rw [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
      grassmannParityMatrix_mul_self]

/-- The involutive Lie algebra automorphism `X ↦ J X J` of `𝔤𝔩ₙ(ℂ)`. -/
def grassmannInvolution (n k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ :=
  (grassmannInvolutionAlgEquiv n k).toLieEquiv

/-- Evaluation of `grassmannInvolution` as conjugation by `grassmannParityMatrix`. -/
@[simp, grind =] theorem grassmannInvolution_apply (n k : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    grassmannInvolution n k X = grassmannParityMatrix n k * X * grassmannParityMatrix n k := (rfl)

/-- Entrywise formula for `grassmannInvolution`. -/
@[simp, grind =] theorem grassmannInvolution_apply_entry (n k : ℕ)
    (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    grassmannInvolution n k X i j =
      (if ((i : ℕ) < k ↔ (j : ℕ) < k) then (1 : ℂ) else -1) * X i j := by
  let d : Fin n → ℂ := fun a ↦ if (a : ℕ) < k then (1 : ℂ) else -1
  change (Matrix.diagonal d * X * Matrix.diagonal d) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k <;> simp [d, hi, hj]

/-- `grassmannInvolution` is involutive. -/
theorem isInvolutive_grassmannInvolution (n k : ℕ) :
    (grassmannInvolution n k).IsInvolutive := grassmannParityMatrix_conj_involutive n k

/-- The Levi subalgebra `𝔨 ⊆ 𝔤𝔩ₙ(ℂ)` of `(k, n - k)` block-diagonal matrices. -/
def leviSubalgebra (n k : ℕ) : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  (grassmannInvolution n k).toLieHom.fixedSubalgebra

/-- Unfolds `leviSubalgebra`. -/
theorem leviSubalgebra_def (n k : ℕ) :
    leviSubalgebra n k = (grassmannInvolution n k).toLieHom.fixedSubalgebra := (rfl)

/-- Characterization of `leviSubalgebra` by invariance under `grassmannInvolution`. -/
theorem mem_leviSubalgebra_iff_involution {n k : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ leviSubalgebra n k ↔ grassmannInvolution n k X = X := LieHom.mem_fixedSubalgebra

/-- Entrywise characterization of `leviSubalgebra`: off-block entries vanish. -/
@[simp, grind =] theorem mem_leviSubalgebra_iff {n k : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ leviSubalgebra n k ↔
      ∀ i j : Fin n, ¬ ((i : ℕ) < k ↔ (j : ℕ) < k) → X i j = 0 := by
  rw [mem_leviSubalgebra_iff_involution, ← Matrix.ext_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i j ↦ ?_⟩
  · have hij' := h i j
    rw [grassmannInvolution_apply_entry, ite_eq_right hij, neg_one_mul] at hij'
    exact CharZero.eq_neg_self_iff.mp hij'.symm
  · by_cases hij : ((i : ℕ) < k ↔ (j : ℕ) < k)
    · rw [grassmannInvolution_apply_entry, ite_eq_left hij, one_mul]
    · rw [grassmannInvolution_apply_entry, h i j hij, mul_zero]

/-- The isotropy complement `𝔭 ⊆ 𝔤𝔩ₙ(ℂ)` of off-block matrices. -/
def isotropySubspace (n k : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  (grassmannInvolution n k).antiFixedSubmodule

/-- Unfolds `isotropySubspace`. -/
theorem isotropySubspace_def (n k : ℕ) :
    isotropySubspace n k = (grassmannInvolution n k).antiFixedSubmodule := (rfl)

/-- Characterization of `isotropySubspace` by anti-invariance under `grassmannInvolution`. -/
theorem mem_isotropySubspace_iff_involution {n k : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ isotropySubspace n k ↔ grassmannInvolution n k X = -X :=
  LieEquiv.mem_antiFixedSubmodule_iff

/-- Entrywise characterization of `isotropySubspace`: block-diagonal entries vanish. -/
@[simp, grind =] theorem mem_isotropySubspace_iff {n k : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ isotropySubspace n k ↔
      ∀ i j : Fin n, ((i : ℕ) < k ↔ (j : ℕ) < k) → X i j = 0 := by
  rw [mem_isotropySubspace_iff_involution, ← Matrix.ext_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i j ↦ ?_⟩
  · have hij' := h i j
    rw [grassmannInvolution_apply_entry, ite_eq_left hij, one_mul, Matrix.neg_apply] at hij'
    exact CharZero.eq_neg_self_iff.mp hij'
  · by_cases hij : ((i : ℕ) < k ↔ (j : ℕ) < k)
    · rw [grassmannInvolution_apply_entry, Matrix.neg_apply, h i j hij, mul_zero, neg_zero]
    · rw [grassmannInvolution_apply_entry, ite_eq_right hij, neg_one_mul, Matrix.neg_apply]

/-- Symmetric-pair decomposition `𝔤𝔩ₙ(ℂ) = 𝔨 ⊕ 𝔭` with `[𝔨, 𝔭] ⊆ 𝔭` and `[𝔭, 𝔭] ⊆ 𝔨`. -/
theorem isSymmetricDecomposition_grassmann (n k : ℕ) :
    LieAlgebra.IsSymmetricDecomposition (leviSubalgebra n k) (isotropySubspace n k) :=
  (isInvolutive_grassmannInvolution n k).isSymmetricDecomposition (IsUnit.mk0 (2 : ℂ) two_ne_zero)

/-- Embedding of `Fin (n - k)` into the complementary block `{k, …, n - 1}` of `Fin n`. -/
def rightBlockIndex {n k : ℕ} (hk : k ≤ n) (p : Fin (n - k)) : Fin n := ⟨k + (p : ℕ), by omega⟩

/-- Value of `rightBlockIndex` in `ℕ`. -/
@[simp, grind =] theorem coe_rightBlockIndex {n k : ℕ} (hk : k ≤ n) (p : Fin (n - k)) :
    (rightBlockIndex hk p : ℕ) = k + (p : ℕ) := (rfl)

/-- `rightBlockIndex` is injective. -/
theorem rightBlockIndex_injective {n k : ℕ} (hk : k ≤ n) :
    Function.Injective (rightBlockIndex hk) := fun _ _ h ↦ by
  have hv := congrArg Fin.val h; simp only [coe_rightBlockIndex] at hv; exact Fin.ext (by omega)

@[simp] theorem castLE_ne_rightBlockIndex {n k : ℕ} (hk : k ≤ n)
    (r : Fin k) (p : Fin (n - k)) : Fin.castLE hk r ≠ rightBlockIndex hk p := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [Fin.val_castLE, coe_rightBlockIndex] at hv; omega

@[simp] theorem rightBlockIndex_ne_castLE {n k : ℕ} (hk : k ≤ n)
    (p : Fin (n - k)) (r : Fin k) : rightBlockIndex hk p ≠ Fin.castLE hk r :=
  (castLE_ne_rightBlockIndex hk r p).symm

private def blockIndexEquiv {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n where
  toFun := Sum.elim (Fin.castLE hk) (rightBlockIndex hk)
  invFun i := if hi : (i : ℕ) < k then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨(i : ℕ) - k, by omega⟩
  left_inv x := by
    cases x with
    | inl r => simp [r.isLt]
    | inr p => have hp : ¬ k + (p : ℕ) < k := by omega
               simp [rightBlockIndex, hp]
  right_inv i := by
    by_cases hi : (i : ℕ) < k
    · simp [hi]
    · simp only [hi, ↓reduceDIte, Sum.elim_inr, rightBlockIndex]
      exact Fin.ext (Nat.add_sub_of_le (not_lt.mp hi))

private theorem sum_fin_split {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k ≤ n)
    (f : Fin n → M) :
    ∑ i : Fin n, f i =
      (∑ r : Fin k, f (Fin.castLE hk r)) + ∑ p : Fin (n - k), f (rightBlockIndex hk p) := by
  rw [← (blockIndexEquiv hk).sum_comp f, Fintype.sum_sum_type]; rfl

/-- Block-diagonal matrix assembled from `A ∈ 𝔤𝔩ₖ(ℂ)` and `D ∈ 𝔤𝔩ₙ₋ₖ(ℂ)`. -/
def blockDiagMatrix {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j : Fin n ↦
    if hi : (i : ℕ) < k then
      if hj : (j : ℕ) < k then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if hj : (j : ℕ) < k then 0 else D ⟨(i : ℕ) - k, by omega⟩ ⟨(j : ℕ) - k, by omega⟩

/-- Entrywise evaluation of `blockDiagMatrix`. -/
theorem blockDiagMatrix_apply {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (i j : Fin n) :
    blockDiagMatrix A D i j =
      if hi : (i : ℕ) < k then
        if hj : (j : ℕ) < k then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if hj : (j : ℕ) < k then 0 else D ⟨(i : ℕ) - k, by omega⟩ ⟨(j : ℕ) - k, by omega⟩ :=
  (rfl)

@[simp, grind =] theorem blockDiagMatrix_apply_left {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (r s : Fin k) :
    blockDiagMatrix A D (Fin.castLE hk r) (Fin.castLE hk s) = A r s := by
  simp [blockDiagMatrix, r.isLt, s.isLt]

@[simp, grind =] theorem blockDiagMatrix_apply_right {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)
    (p q : Fin (n - k)) :
    blockDiagMatrix A D (rightBlockIndex hk p) (rightBlockIndex hk q) = D p q := by
  simp [blockDiagMatrix]

@[simp, grind =] theorem blockDiagMatrix_apply_left_right {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)
    (r : Fin k) (p : Fin (n - k)) :
    blockDiagMatrix A D (Fin.castLE hk r) (rightBlockIndex hk p) = 0 := by
  simp [blockDiagMatrix, r.isLt]

@[simp, grind =] theorem blockDiagMatrix_apply_right_left {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)
    (p : Fin (n - k)) (r : Fin k) :
    blockDiagMatrix A D (rightBlockIndex hk p) (Fin.castLE hk r) = 0 := by
  simp [blockDiagMatrix, r.isLt]

theorem blockDiagMatrix_mem_leviSubalgebra {n k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) :
    blockDiagMatrix A D ∈ leviSubalgebra n k := by
  rw [mem_leviSubalgebra_iff]; intro i j hij
  by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k <;> simp_all [blockDiagMatrix]

private theorem blockDiagMatrix_mul {n k : ℕ} (hk : k ≤ n)
    (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) (D₁ D₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) :
    blockDiagMatrix A₁ D₁ * blockDiagMatrix A₂ D₂ = blockDiagMatrix (A₁ * A₂) (D₁ * D₂) := by
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨x, rfl⟩ := (blockIndexEquiv hk).surjective i
  obtain ⟨y, rfl⟩ := (blockIndexEquiv hk).surjective j
  rw [Matrix.mul_apply, sum_fin_split hk]
  cases x <;> cases y <;> simp [blockIndexEquiv, Matrix.mul_apply]

private theorem blockDiagMatrix_add {n k : ℕ}
    (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) (D₁ D₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) :
    blockDiagMatrix (A₁ + A₂) (D₁ + D₂) = blockDiagMatrix A₁ D₁ + blockDiagMatrix A₂ D₂ := by
  ext i j
  by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k <;> simp [blockDiagMatrix, hi, hj]

private theorem blockDiagMatrix_smul {n k : ℕ} (c : ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) :
    blockDiagMatrix (c • A) (c • D) = c • blockDiagMatrix A D := by
  ext i j
  by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k <;> simp [blockDiagMatrix, hi, hj]

/-- Lie algebra isomorphism `𝔤𝔩ₖ(ℂ) × 𝔤𝔩ₙ₋ₖ(ℂ) ≃ₗ⁅ℂ⁆ 𝔨` onto the Levi subalgebra. -/
def leviEquivProd {n k : ℕ} (hk : k ≤ n) :
    (Matrix (Fin k) (Fin k) ℂ × Matrix (Fin (n - k)) (Fin (n - k)) ℂ) ≃ₗ⁅ℂ⁆
      leviSubalgebra n k where
  toFun p := ⟨blockDiagMatrix p.1 p.2, blockDiagMatrix_mem_leviSubalgebra p.1 p.2⟩
  invFun X :=
    (Matrix.of fun r s : Fin k ↦ (X : Matrix (Fin n) (Fin n) ℂ) (Fin.castLE hk r) (Fin.castLE hk s),
     Matrix.of fun p q : Fin (n - k) ↦
       (X : Matrix (Fin n) (Fin n) ℂ) (rightBlockIndex hk p) (rightBlockIndex hk q))
  left_inv p := by ext <;> simp
  right_inv X := by
    apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_
    obtain ⟨x, rfl⟩ := (blockIndexEquiv hk).surjective i
    obtain ⟨y, rfl⟩ := (blockIndexEquiv hk).surjective j
    cases x with
    | inl r =>
      cases y with
      | inl s => simp [blockIndexEquiv]
      | inr q =>
        change blockDiagMatrix _ _ (Fin.castLE hk r) (rightBlockIndex hk q) = _
        rw [blockDiagMatrix_apply_left_right]
        exact (mem_leviSubalgebra_iff.mp X.2 _ _ (by
          have hr := r.isLt
          have h1 : ((blockIndexEquiv hk (Sum.inl r) : Fin n) : ℕ) = r := rfl
          have h2 : ((blockIndexEquiv hk (Sum.inr q) : Fin n) : ℕ) = k + q := rfl
          rw [h1, h2]; omega)).symm
    | inr p =>
      cases y with
      | inl s =>
        change blockDiagMatrix _ _ (rightBlockIndex hk p) (Fin.castLE hk s) = _
        rw [blockDiagMatrix_apply_right_left]
        exact (mem_leviSubalgebra_iff.mp X.2 _ _ (by
          have hs := s.isLt
          have h1 : ((blockIndexEquiv hk (Sum.inr p) : Fin n) : ℕ) = k + p := rfl
          have h2 : ((blockIndexEquiv hk (Sum.inl s) : Fin n) : ℕ) = s := rfl
          rw [h1, h2]; omega)).symm
      | inr q => simp [blockIndexEquiv]
  map_add' p q := Subtype.ext (blockDiagMatrix_add p.1 q.1 p.2 q.2)
  map_smul' c p := Subtype.ext (blockDiagMatrix_smul c p.1 p.2)
  map_lie' {p q} := Subtype.ext <| by
    change blockDiagMatrix (p.1 * q.1 - q.1 * p.1) (p.2 * q.2 - q.2 * p.2) =
      blockDiagMatrix p.1 p.2 * blockDiagMatrix q.1 q.2 -
        blockDiagMatrix q.1 q.2 * blockDiagMatrix p.1 p.2
    rw [blockDiagMatrix_mul hk, blockDiagMatrix_mul hk, sub_eq_add_neg, sub_eq_add_neg,
      ← neg_one_smul ℂ (q.1 * p.1), ← neg_one_smul ℂ (q.2 * p.2), blockDiagMatrix_add,
      blockDiagMatrix_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Coercing `leviEquivProd hk (A, D)` to `Matrix (Fin n) (Fin n) ℂ` gives `blockDiagMatrix A D`. -/
@[simp, grind =] theorem coe_leviEquivProd_apply {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) :
    (leviEquivProd hk (A, D) : Matrix (Fin n) (Fin n) ℂ) = blockDiagMatrix A D := (rfl)

/-- `leviEquivProd` maps `(E_{r, s}, 0)` to the embedded upper-left matrix unit. -/
@[grind =] theorem coe_leviEquivProd_single_left {n k : ℕ} (hk : k ≤ n)
    (r s : Fin k) (a : ℂ) :
    (leviEquivProd hk (Matrix.single r s a, 0) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.single (Fin.castLE hk r) (Fin.castLE hk s) a := by
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨x, rfl⟩ := (blockIndexEquiv hk).surjective i
  obtain ⟨y, rfl⟩ := (blockIndexEquiv hk).surjective j
  cases x <;> cases y <;> simp [blockIndexEquiv, Matrix.single, Fin.castLE_inj]

/-- `leviEquivProd` maps `(0, E_{p, q})` to the embedded lower-right matrix unit. -/
@[grind =] theorem coe_leviEquivProd_single_right {n k : ℕ} (hk : k ≤ n)
    (p q : Fin (n - k)) (a : ℂ) :
    (leviEquivProd hk (0, Matrix.single p q a) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.single (rightBlockIndex hk p) (rightBlockIndex hk q) a := by
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨x, rfl⟩ := (blockIndexEquiv hk).surjective i
  obtain ⟨y, rfl⟩ := (blockIndexEquiv hk).surjective j
  cases x <;> cases y <;>
    simp [blockIndexEquiv, Matrix.single, (rightBlockIndex_injective hk).eq_iff]

/-- First projection of `(leviEquivProd hk).symm`. -/
@[simp, grind =] theorem leviEquivProd_symm_fst_apply {n k : ℕ} (hk : k ≤ n)
    (X : leviSubalgebra n k) (r s : Fin k) :
    ((leviEquivProd hk).symm X).1 r s =
      (X : Matrix (Fin n) (Fin n) ℂ) (Fin.castLE hk r) (Fin.castLE hk s) := (rfl)

/-- Second projection of `(leviEquivProd hk).symm`. -/
@[simp, grind =] theorem leviEquivProd_symm_snd_apply {n k : ℕ} (hk : k ≤ n)
    (X : leviSubalgebra n k) (p q : Fin (n - k)) :
    ((leviEquivProd hk).symm X).2 p q =
      (X : Matrix (Fin n) (Fin n) ℂ) (rightBlockIndex hk p) (rightBlockIndex hk q) := (rfl)

/-! ### Section 2: Trace form on `𝔭`, Clifford algebra `Cl(𝔭)`, and spin module `S = ⋀ 𝔭⁺` -/

/-- Restriction of the matrix trace bilinear form `(X, Y) ↦ tr(X Y)` to `𝔭`. -/
def isotropyBilinForm (n k : ℕ) : LinearMap.BilinForm ℂ (isotropySubspace n k) :=
  LinearMap.mk₂ ℂ
    (fun X Y ↦ ((X : Matrix (Fin n) (Fin n) ℂ) * (Y : Matrix (Fin n) (Fin n) ℂ)).trace)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp)

/-- Evaluation of `isotropyBilinForm` as matrix product trace. -/
@[simp, grind =] theorem isotropyBilinForm_apply (n k : ℕ) (X Y : isotropySubspace n k) :
    isotropyBilinForm n k X Y =
      ((X : Matrix (Fin n) (Fin n) ℂ) * (Y : Matrix (Fin n) (Fin n) ℂ)).trace := (rfl)

/-- Symmetry of `isotropyBilinForm`. -/
theorem isotropyBilinForm_comm (n k : ℕ) (X Y : isotropySubspace n k) :
    isotropyBilinForm n k X Y = isotropyBilinForm n k Y X :=
  Matrix.trace_mul_comm (X : Matrix (Fin n) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ)

/-- `isotropyBilinForm` is symmetric. -/
theorem isSymm_isotropyBilinForm (n k : ℕ) : (isotropyBilinForm n k).IsSymm :=
  ⟨isotropyBilinForm_comm n k⟩

private theorem single_mem_isotropySubspace {n k : ℕ} {i j : Fin n}
    (hij : ¬ ((i : ℕ) < k ↔ (j : ℕ) < k)) (a : ℂ) :
    Matrix.single i j a ∈ isotropySubspace n k := by
  rw [mem_isotropySubspace_iff]; intro i' j' h'
  have hne : ¬ (i = i' ∧ j = j') := by rintro ⟨rfl, rfl⟩; exact hij h'
  simp [Matrix.single, hne]

/-- The trace bilinear form restricted to `𝔭` is nondegenerate. -/
theorem nondegenerate_isotropyBilinForm (n k : ℕ) :
    (isotropyBilinForm n k).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX; apply Subtype.ext; ext i j
  by_cases hij : ((i : ℕ) < k ↔ (j : ℕ) < k)
  · exact mem_isotropySubspace_iff.mp X.2 i j hij
  · have htr : isotropyBilinForm n k X
        ⟨Matrix.single j i 1, single_mem_isotropySubspace (fun h ↦ hij h.symm) 1⟩ = 0 :=
      LinearMap.congr_fun hX _
    rw [isotropyBilinForm_apply, Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul] at htr
    exact htr

/-- The quadratic form `Q(X) = tr(X²)` on `𝔭`. -/
def isotropyQuadraticForm (n k : ℕ) : QuadraticForm ℂ (isotropySubspace n k) :=
  (isotropyBilinForm n k).toQuadraticMap

/-- Evaluation of `isotropyQuadraticForm` as `tr(X²)`. -/
@[simp, grind =] theorem isotropyQuadraticForm_apply (n k : ℕ) (X : isotropySubspace n k) :
    isotropyQuadraticForm n k X =
      ((X : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace := (rfl)

/-- Pointwise evaluation of `QuadraticMap.polar (isotropyQuadraticForm n k)`. -/
@[simp, grind =] theorem polar_isotropyQuadraticForm (n k : ℕ) (X Y : isotropySubspace n k) :
    QuadraticMap.polar (isotropyQuadraticForm n k) X Y = 2 * isotropyBilinForm n k X Y := by
  simp only [QuadraticMap.polar, isotropyQuadraticForm_apply, Submodule.coe_add, add_mul, mul_add,
    Matrix.trace_add, isotropyBilinForm_apply]
  rw [Matrix.trace_mul_comm (Y : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ)]; ring

/-- The polar bilinear form of `isotropyQuadraticForm` is `2 • isotropyBilinForm`. -/
@[simp, grind =] theorem polarBilin_isotropyQuadraticForm (n k : ℕ) :
    QuadraticMap.polarBilin (isotropyQuadraticForm n k) = (2 : ℂ) • isotropyBilinForm n k := by
  ext X Y; exact polar_isotropyQuadraticForm n k X Y

/-- Anticommutation relation `ι X * ι Y + ι Y * ι X = 2 B(X, Y)` inside `Cl(𝔭)`. -/
theorem ι_mul_ι_add_swap_isotropyQuadraticForm (n k : ℕ) (X Y : isotropySubspace n k) :
    ι (isotropyQuadraticForm n k) X * ι (isotropyQuadraticForm n k) Y +
        ι (isotropyQuadraticForm n k) Y * ι (isotropyQuadraticForm n k) X =
      algebraMap ℂ (CliffordAlgebra (isotropyQuadraticForm n k))
        (2 * isotropyBilinForm n k X Y) := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap, polar_isotropyQuadraticForm]

/-- Nondegeneracy of `isotropyQuadraticForm`. -/
theorem nondegenerate_isotropyQuadraticForm (n k : ℕ) :
    (isotropyQuadraticForm n k).Nondegenerate :=
  let _ : Invertible (2 : ℂ) := (IsUnit.mk0 (2 : ℂ) two_ne_zero).invertible
  (nondegenerate_isotropyBilinForm n k).toQuadraticMap
    (LinearMap.ext₂ fun X Y ↦ isotropyBilinForm_comm n k Y X)

/-- Upper-right isotropic block `𝔭⁺ ⊆ 𝔭` (entries `(i, j)` with `i < k ≤ j`). -/
def isotropyPlus (n k : ℕ) : Submodule ℂ (isotropySubspace n k) where
  carrier := {X | ∀ i j : Fin n, ¬ ((i : ℕ) < k ∧ k ≤ (j : ℕ)) →
    (X : Matrix (Fin n) (Fin n) ℂ) i j = 0}
  add_mem' {X Y} hX hY i j hij := by simp [hX i j hij, hY i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {_} hX i j hij := by simp [hX i j hij]

@[simp, grind =] theorem mem_isotropyPlus_iff {n k : ℕ} {X : isotropySubspace n k} :
    X ∈ isotropyPlus n k ↔
      ∀ i j : Fin n, ¬ ((i : ℕ) < k ∧ k ≤ (j : ℕ)) → (X : Matrix (Fin n) (Fin n) ℂ) i j = 0 :=
  Iff.rfl

/-- Lower-left isotropic block `𝔭⁻ ⊆ 𝔭` (entries `(i, j)` with `k ≤ i` and `j < k`). -/
def isotropyMinus (n k : ℕ) : Submodule ℂ (isotropySubspace n k) where
  carrier := {X | ∀ i j : Fin n, ¬ (k ≤ (i : ℕ) ∧ (j : ℕ) < k) →
    (X : Matrix (Fin n) (Fin n) ℂ) i j = 0}
  add_mem' {X Y} hX hY i j hij := by simp [hX i j hij, hY i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {_} hX i j hij := by simp [hX i j hij]

@[simp, grind =] theorem mem_isotropyMinus_iff {n k : ℕ} {X : isotropySubspace n k} :
    X ∈ isotropyMinus n k ↔
      ∀ i j : Fin n, ¬ (k ≤ (i : ℕ) ∧ (j : ℕ) < k) → (X : Matrix (Fin n) (Fin n) ℂ) i j = 0 :=
  Iff.rfl

private def isotropyPlusProj (n k : ℕ) : isotropySubspace n k →ₗ[ℂ] isotropyPlus n k where
  toFun X := ⟨⟨Matrix.of fun i j : Fin n ↦
    if (i : ℕ) < k ∧ k ≤ (j : ℕ) then (X : Matrix (Fin n) (Fin n) ℂ) i j else 0, by
      rw [mem_isotropySubspace_iff]; intro i j hij; simp only [Matrix.of_apply, ite_eq_right_iff]
      rintro ⟨_, _⟩; omega⟩, fun i j hij ↦ by simp [hij]⟩
  map_add' _ _ := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]
    split_ifs <;> simp

private def isotropyMinusProj (n k : ℕ) : isotropySubspace n k →ₗ[ℂ] isotropyMinus n k where
  toFun X := ⟨⟨Matrix.of fun i j : Fin n ↦
    if k ≤ (i : ℕ) ∧ (j : ℕ) < k then (X : Matrix (Fin n) (Fin n) ℂ) i j else 0, by
      rw [mem_isotropySubspace_iff]; intro i j hij; simp only [Matrix.of_apply, ite_eq_right_iff]
      rintro ⟨_, _⟩; omega⟩, fun i j hij ↦ by simp [hij]⟩
  map_add' _ _ := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- Transpose equivalence `𝔭⁺ ≃ₗ[ℂ] 𝔭⁻`. -/
def isotropyTransposeEquiv (n k : ℕ) : isotropyPlus n k ≃ₗ[ℂ] isotropyMinus n k where
  toFun X := ⟨⟨(X.1 : Matrix (Fin n) (Fin n) ℂ)ᵀ,
    mem_isotropySubspace_iff.mpr fun i j hij ↦ mem_isotropySubspace_iff.mp X.1.2 j i hij.symm⟩,
    fun i j hij ↦ X.2 j i (by omega)⟩
  invFun Y := ⟨⟨(Y.1 : Matrix (Fin n) (Fin n) ℂ)ᵀ,
    mem_isotropySubspace_iff.mpr fun i j hij ↦ mem_isotropySubspace_iff.mp Y.1.2 j i hij.symm⟩,
    fun i j hij ↦ Y.2 j i (by omega)⟩
  left_inv _ := by apply Subtype.ext; apply Subtype.ext; exact Matrix.transpose_transpose _
  right_inv _ := by apply Subtype.ext; apply Subtype.ext; exact Matrix.transpose_transpose _
  map_add' _ _ := by apply Subtype.ext; apply Subtype.ext; exact Matrix.transpose_add _ _
  map_smul' _ _ := by apply Subtype.ext; apply Subtype.ext; exact Matrix.transpose_smul _ _

private theorem isotropic_isotropyPlus (n k : ℕ) (X : isotropyPlus n k) :
    isotropyQuadraticForm n k X.1 = 0 := by
  rw [isotropyQuadraticForm_apply, Matrix.trace]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hi : (i : ℕ) < k
  · rw [X.2 l i (by omega), mul_zero]
  · rw [X.2 i l (by omega), zero_mul]

private theorem isotropic_isotropyMinus (n k : ℕ) (Y : isotropyMinus n k) :
    isotropyQuadraticForm n k Y.1 = 0 := by
  rw [isotropyQuadraticForm_apply, Matrix.trace]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hi : (i : ℕ) < k
  · rw [Y.2 i l (by omega), zero_mul]
  · rw [Y.2 l i (by omega), mul_zero]

/-- Upper-right matrix unit `e^+_{r, p} ∈ 𝔭⁺` for `(r, p) ∈ Fin k × Fin (n - k)`. -/
def isotropyPlusUnit {n k : ℕ} (hk : k ≤ n) (rp : Fin k × Fin (n - k)) : isotropyPlus n k :=
  ⟨⟨Matrix.single (Fin.castLE hk rp.1) (rightBlockIndex hk rp.2) 1,
    single_mem_isotropySubspace (by simp [rp.1.isLt]) 1⟩,
    fun i j hij ↦ by
      have hne : ¬ (Fin.castLE hk rp.1 = i ∧ rightBlockIndex hk rp.2 = j) := by
        rintro ⟨rfl, rfl⟩; exact hij ⟨rp.1.isLt, by simp⟩
      simp [Matrix.single, hne]⟩

/-- Lower-left matrix unit `e^-_{p, r} ∈ 𝔭⁻` indexed by `(r, p) ∈ Fin k × Fin (n - k)`. -/
def isotropyMinusUnit {n k : ℕ} (hk : k ≤ n) (rp : Fin k × Fin (n - k)) : isotropyMinus n k :=
  isotropyTransposeEquiv n k (isotropyPlusUnit hk rp)

@[simp, grind =] theorem isotropyTransposeEquiv_isotropyPlusUnit {n k : ℕ} (hk : k ≤ n)
    (rp : Fin k × Fin (n - k)) :
    isotropyTransposeEquiv n k (isotropyPlusUnit hk rp) = isotropyMinusUnit hk rp := (rfl)

@[simp, grind =] theorem coe_isotropyPlusUnit {n k : ℕ} (hk : k ≤ n) (rp : Fin k × Fin (n - k)) :
    ((isotropyPlusUnit hk rp : isotropySubspace n k) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.single (Fin.castLE hk rp.1) (rightBlockIndex hk rp.2) 1 := (rfl)

@[simp, grind =] theorem coe_isotropyMinusUnit {n k : ℕ} (hk : k ≤ n) (rp : Fin k × Fin (n - k)) :
    ((isotropyMinusUnit hk rp : isotropySubspace n k) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.single (rightBlockIndex hk rp.2) (Fin.castLE hk rp.1) 1 :=
  Matrix.transpose_single (Fin.castLE hk rp.1) (rightBlockIndex hk rp.2) (1 : ℂ)

theorem isotropyBilinForm_plusUnit_minusUnit {n k : ℕ} (hk : k ≤ n)
    (rp sq : Fin k × Fin (n - k)) :
    isotropyBilinForm n k (isotropyPlusUnit hk rp).1 (isotropyMinusUnit hk sq).1 =
      if rp = sq then 1 else 0 := by
  rw [isotropyBilinForm_apply, coe_isotropyPlusUnit, coe_isotropyMinusUnit,
    Matrix.trace_single_mul, one_smul]
  rcases rp with ⟨r, p⟩; rcases sq with ⟨s, q⟩
  by_cases hp : p = q <;> by_cases hr : r = s <;>
    simp [Matrix.single, (rightBlockIndex_injective hk).eq_iff, Fin.castLE_inj, hp, hr, eq_comm]

/-- Linear equivalence `(Lex (Fin k × Fin (n - k)) → ℂ) ≃ₗ[ℂ] 𝔭⁺`. -/
def isotropyPlusCoordEquiv {n k : ℕ} (hk : k ≤ n) :
    (Lex (Fin k × Fin (n - k)) → ℂ) ≃ₗ[ℂ] isotropyPlus n k where
  toFun f := ∑ x : Lex (Fin k × Fin (n - k)), f x • isotropyPlusUnit hk (ofLex x)
  invFun X x :=
    (X.1 : Matrix (Fin n) (Fin n) ℂ) (Fin.castLE hk (ofLex x).1) (rightBlockIndex hk (ofLex x).2)
  left_inv f := by
    funext x
    simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, coe_isotropyPlusUnit]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      have hne : ¬ (Fin.castLE hk (ofLex y).1 = Fin.castLE hk (ofLex x).1 ∧
          rightBlockIndex hk (ofLex y).2 = rightBlockIndex hk (ofLex x).2) := by
        rintro ⟨h1, h2⟩
        exact hyx (toLex_inj.mp (Prod.ext (Fin.castLE_inj.mp h1) (rightBlockIndex_injective hk h2)))
      rw [Matrix.single, Matrix.of_apply, ite_eq_right hne, mul_zero]
    · exact fun hx ↦ absurd (Finset.mem_univ x) hx
  right_inv X := by
    apply Subtype.ext; apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_
    simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, coe_isotropyPlusUnit]
    by_cases hi : (i : ℕ) < k
    · by_cases hj : k ≤ (j : ℕ)
      · let r : Fin k := ⟨i, hi⟩
        let p : Fin (n - k) := ⟨(j : ℕ) - k, by omega⟩
        have hr : Fin.castLE hk r = i := rfl
        have hp : rightBlockIndex hk p = j := Fin.ext (Nat.add_sub_of_le hj)
        rw [← hr, ← hp, Finset.sum_eq_single (toLex (r, p))]
        · simp
        · intro x _ hx
          have hne : ¬ (Fin.castLE hk (ofLex x).1 = Fin.castLE hk r ∧
              rightBlockIndex hk (ofLex x).2 = rightBlockIndex hk p) := by
            rintro ⟨h1, h2⟩
            have hxy : ofLex x = (r, p) :=
              Prod.ext (Fin.castLE_inj.mp h1) (rightBlockIndex_injective hk h2)
            exact hx (by simp [← hxy])
          rw [Matrix.single, Matrix.of_apply, ite_eq_right hne, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero fun x _ ↦ ?_, X.2 i j (by omega)]
        have hne : ¬ (Fin.castLE hk (ofLex x).1 = i ∧ rightBlockIndex hk (ofLex x).2 = j) := by
          rintro ⟨_, rfl⟩; simp at hj
        rw [Matrix.single, Matrix.of_apply, ite_eq_right hne, mul_zero]
    · rw [Finset.sum_eq_zero fun x _ ↦ ?_, X.2 i j (by omega)]
      have hne : ¬ (Fin.castLE hk (ofLex x).1 = i ∧ rightBlockIndex hk (ofLex x).2 = j) := by
        rintro ⟨rfl, _⟩; exact hi (ofLex x).1.isLt
      rw [Matrix.single, Matrix.of_apply, ite_eq_right hne, mul_zero]
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

/-- Standard matrix-unit basis of `𝔭⁺` indexed by `Lex (Fin k × Fin (n - k))`. -/
noncomputable def isotropyPlusBasis {n k : ℕ} (hk : k ≤ n) :
    Module.Basis (Lex (Fin k × Fin (n - k))) ℂ (isotropyPlus n k) :=
  (Pi.basisFun ℂ (Lex (Fin k × Fin (n - k)))).map (isotropyPlusCoordEquiv hk)

@[simp, grind =] theorem isotropyPlusBasis_apply {n k : ℕ} (hk : k ≤ n)
    (x : Lex (Fin k × Fin (n - k))) :
    isotropyPlusBasis hk x = isotropyPlusUnit hk (ofLex x) := by
  simp [isotropyPlusBasis, isotropyPlusCoordEquiv, Pi.single_apply]

/-- Linear equivalence `(Lex (Fin k × Fin (n - k)) → ℂ) ≃ₗ[ℂ] 𝔭⁻`. -/
def isotropyMinusCoordEquiv {n k : ℕ} (hk : k ≤ n) :
    (Lex (Fin k × Fin (n - k)) → ℂ) ≃ₗ[ℂ] isotropyMinus n k :=
  (isotropyPlusCoordEquiv hk).trans (isotropyTransposeEquiv n k)

/-- Every element `X : isotropyPlus n k` expands as a finite sum of `isotropyPlusUnit`. -/
theorem eq_sum_isotropyPlusUnit {n k : ℕ} (hk : k ≤ n) (X : isotropyPlus n k) :
    X = ∑ x : Lex (Fin k × Fin (n - k)),
      (isotropyPlusCoordEquiv hk).symm X x • isotropyPlusUnit hk (ofLex x) :=
  ((isotropyPlusCoordEquiv hk).apply_symm_apply X).symm

/-- Every element `Y : isotropyMinus n k` expands as a finite sum of `isotropyMinusUnit`. -/
theorem eq_sum_isotropyMinusUnit {n k : ℕ} (hk : k ≤ n) (Y : isotropyMinus n k) :
    Y = ∑ x : Lex (Fin k × Fin (n - k)),
      (isotropyMinusCoordEquiv hk).symm Y x • isotropyMinusUnit hk (ofLex x) := by
  have h := ((isotropyMinusCoordEquiv hk).apply_symm_apply Y).symm
  conv_lhs => rw [h]
  change (isotropyTransposeEquiv n k)
      ((isotropyPlusCoordEquiv hk) ((isotropyMinusCoordEquiv hk).symm Y)) = _
  change (isotropyTransposeEquiv n k)
      (∑ x, (isotropyMinusCoordEquiv hk).symm Y x • isotropyPlusUnit hk (ofLex x)) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul]; rfl

private noncomputable def grassmannPairingEquiv {n k : ℕ} (hk : k ≤ n) :
    isotropyMinus n k ≃ₗ[ℂ] Module.Dual ℂ (isotropyPlus n k) where
  toFun Y :=
    { toFun := fun X ↦ QuadraticMap.polar (isotropyQuadraticForm n k) X.1 Y.1
      map_add' := fun _ _ ↦ by simp [Submodule.coe_add]
      map_smul' := fun _ _ ↦ by
        simp only [SetLike.val_smul, polar_isotropyQuadraticForm, map_smul,
          LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  invFun φ := (1 / 2 : ℂ) • ∑ x : Lex (Fin k × Fin (n - k)),
    φ (isotropyPlusUnit hk (ofLex x)) • isotropyMinusUnit hk (ofLex x)
  left_inv Y := by
    conv_rhs => rw [← (isotropyMinusCoordEquiv hk).right_inv Y]
    change (1 / 2 : ℂ) • ∑ x : Lex (Fin k × Fin (n - k)),
        QuadraticMap.polar (isotropyQuadraticForm n k)
          (isotropyPlusUnit hk (ofLex x)).1 Y.1 • isotropyMinusUnit hk (ofLex x) =
      isotropyTransposeEquiv n k (∑ x : Lex (Fin k × Fin (n - k)),
        ((Y.1 : Matrix (Fin n) (Fin n) ℂ)ᵀ (Fin.castLE hk (ofLex x).1)
          (rightBlockIndex hk (ofLex x).2)) • isotropyPlusUnit hk (ofLex x))
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, polar_isotropyQuadraticForm, isotropyBilinForm_apply, coe_isotropyPlusUnit,
      Matrix.trace_single_mul, one_smul, Matrix.transpose_apply, smul_smul]
    change ((1 / 2 : ℂ) * (2 * _)) • isotropyMinusUnit hk (ofLex x) =
      _ • isotropyMinusUnit hk (ofLex x)
    congr 1; ring
  right_inv φ := by
    refine (isotropyPlusBasis hk).ext fun x ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, polar_isotropyQuadraticForm,
      isotropyPlusBasis_apply, SetLike.val_smul, Submodule.coe_sum,
      map_smul, map_sum, isotropyBilinForm_plusUnit_minusUnit, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      have hne : ofLex x ≠ ofLex y := fun h ↦ hyx (toLex_inj.mp h.symm)
      simp [hne]
    · exact fun hx ↦ absurd (Finset.mem_univ x) hx
  map_add' _ _ := by ext X; simp [polar_isotropyQuadraticForm]
  map_smul' _ _ := by
    ext X
    simp only [LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, polar_isotropyQuadraticForm,
      map_smul, smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply]; ring

/-- Polarization `𝔭 = 𝔭⁺ ⊕ 𝔭⁻` of `isotropyQuadraticForm`. -/
noncomputable def grassmannPolarization {n k : ℕ} (hk : k ≤ n) :
    TauCeti.SpinPolarizationData (isotropyQuadraticForm n k) where
  W := isotropyPlus n k
  W' := isotropyMinus n k
  line := ⊥
  decompositionEquiv :=
    { toFun := fun x ↦ x.1.1.1 + x.1.2.1 + x.2.1
      invFun := fun X ↦ ((isotropyPlusProj n k X, isotropyMinusProj n k X), 0)
      left_inv := fun x ↦ by
        rcases x with ⟨⟨X, Y⟩, z⟩
        have hz : z = 0 := Subsingleton.elim z 0; subst hz
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · apply Subtype.ext; apply Subtype.ext; ext i j
          simp only [ZeroMemClass.coe_zero, add_zero, isotropyPlusProj, LinearMap.coe_mk,
            AddHom.coe_mk, Submodule.coe_add, Matrix.add_apply, Matrix.of_apply]
          by_cases h : (i : ℕ) < k ∧ k ≤ (j : ℕ)
          · rw [ite_eq_left h, Y.2 i j (by omega), add_zero]
          · rw [ite_eq_right h, X.2 i j h]
        · apply Subtype.ext; apply Subtype.ext; ext i j
          simp only [ZeroMemClass.coe_zero, add_zero, isotropyMinusProj, LinearMap.coe_mk,
            AddHom.coe_mk, Submodule.coe_add, Matrix.add_apply, Matrix.of_apply]
          by_cases h : k ≤ (i : ℕ) ∧ (j : ℕ) < k
          · rw [ite_eq_left h, X.2 i j (by omega), zero_add]
          · rw [ite_eq_right h, Y.2 i j h]
      right_inv := fun X ↦ by
        apply Subtype.ext; ext i j
        simp only [ZeroMemClass.coe_zero, add_zero, Submodule.coe_add, Matrix.add_apply,
          isotropyPlusProj, isotropyMinusProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
          exact (mem_isotropySubspace_iff.mp X.2 i j (by simp [hi, hj])).symm
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
          exact (mem_isotropySubspace_iff.mp X.2 i j (by simp [hi, hj])).symm
      map_add' := fun _ _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ by simp [smul_add] }
  decompositionEquiv_apply _ := rfl
  isotropic_W := isotropic_isotropyPlus n k
  isotropic_W' := isotropic_isotropyMinus n k
  pairingEquiv := grassmannPairingEquiv hk
  pairingEquiv_apply _ _ := rfl
  pairing_separatingLeft X hX := by
    apply (isotropyPlusCoordEquiv hk).symm.injective; rw [map_zero]; funext x
    have hx := hX (isotropyMinusUnit hk (ofLex x))
    rw [polar_isotropyQuadraticForm, isotropyBilinForm_apply, coe_isotropyMinusUnit,
      Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul] at hx
    change (X.1 : Matrix (Fin n) (Fin n) ℂ) (Fin.castLE hk (ofLex x).1)
      (rightBlockIndex hk (ofLex x).2) = 0
    linear_combination hx / 2
  lineCoordinate := 0
  lineCoordinate_injective a b _ := Subsingleton.elim a b
  lineCoordinate_sq z := by have hz : z = 0 := Subsingleton.elim z 0; subst hz; simp
  line_orthogonal_W z _ := by have hz : z = 0 := Subsingleton.elim z 0; subst hz; simp
  line_orthogonal_W' z _ := by have hz : z = 0 := Subsingleton.elim z 0; subst hz; simp

@[simp] theorem grassmannPolarization_W {n k : ℕ} (hk : k ≤ n) :
    (grassmannPolarization hk).W = isotropyPlus n k := (rfl)

@[simp] theorem grassmannPolarization_W' {n k : ℕ} (hk : k ≤ n) :
    (grassmannPolarization hk).W' = isotropyMinus n k := (rfl)

@[simp] theorem grassmannPolarization_line {n k : ℕ} (hk : k ≤ n) :
    (grassmannPolarization hk).line = ⊥ := (rfl)

/-- Linear equivalence identifying `isotropyPlus n k` with `(grassmannPolarization hk).W`. -/
noncomputable def isotropyPlusEquivW {n k : ℕ} (hk : k ≤ n) :
    isotropyPlus n k ≃ₗ[ℂ] (grassmannPolarization hk).W :=
  LinearEquiv.ofEq _ _ (grassmannPolarization_W hk).symm

@[simp] theorem coe_isotropyPlusEquivW {n k : ℕ} (hk : k ≤ n) (X : isotropyPlus n k) :
    ((isotropyPlusEquivW hk X : (grassmannPolarization hk).W) : isotropySubspace n k) = X.1 := by
  simp [isotropyPlusEquivW]

@[simp] theorem coe_isotropyPlusEquivW_symm {n k : ℕ} (hk : k ≤ n)
    (X : (grassmannPolarization hk).W) :
    ((isotropyPlusEquivW hk).symm X : isotropyPlus n k).1 = X.1 := by
  simp [isotropyPlusEquivW]

/-- Linear equivalence identifying `isotropyMinus n k` with `(grassmannPolarization hk).W'`. -/
noncomputable def isotropyMinusEquivW' {n k : ℕ} (hk : k ≤ n) :
    isotropyMinus n k ≃ₗ[ℂ] (grassmannPolarization hk).W' :=
  LinearEquiv.ofEq _ _ (grassmannPolarization_W' hk).symm

@[simp] theorem coe_isotropyMinusEquivW' {n k : ℕ} (hk : k ≤ n) (Y : isotropyMinus n k) :
    ((isotropyMinusEquivW' hk Y : (grassmannPolarization hk).W') : isotropySubspace n k) = Y.1 := by
  simp [isotropyMinusEquivW']

@[simp] theorem coe_isotropyMinusEquivW'_symm {n k : ℕ} (hk : k ≤ n)
    (Y : (grassmannPolarization hk).W') :
    ((isotropyMinusEquivW' hk).symm Y : isotropyMinus n k).1 = Y.1 := by
  simp [isotropyMinusEquivW']

theorem subsingleton_grassmannPolarization_line {n k : ℕ} (hk : k ≤ n) :
    Subsingleton (grassmannPolarization hk).line := by
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  have ha : a.1 ∈ (⊥ : Submodule ℂ (isotropySubspace n k)) := by
    rw [← grassmannPolarization_line hk]; exact a.2
  have hb : b.1 ∈ (⊥ : Submodule ℂ (isotropySubspace n k)) := by
    rw [← grassmannPolarization_line hk]; exact b.2
  rw [Submodule.mem_bot] at ha hb
  exact ha.trans hb.symm

/-- Every element of `(grassmannPolarization hk).line` is zero. -/
theorem grassmannPolarization_line_eq_zero {n k : ℕ} (hk : k ≤ n)
    (z : (grassmannPolarization hk).line) : z = 0 :=
  @Subsingleton.elim _ (subsingleton_grassmannPolarization_line hk) z 0

/-- Dimension of `𝔭⁺`: `dim_ℂ 𝔭⁺ = k (n - k)`. -/
@[simp] theorem finrank_isotropyPlus {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (isotropyPlus n k) = k * (n - k) := by
  rw [(isotropyPlusCoordEquiv hk).symm.finrank_eq, Module.finrank_pi, Fintype.card_lex,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Dimension of `𝔭`: `dim_ℂ 𝔭 = 2 k (n - k)`. -/
@[simp] theorem finrank_isotropySubspace {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (isotropySubspace n k) = 2 * (k * (n - k)) := by
  obtain ⟨l, hl⟩ := (grassmannPolarization hk).even_finrank_of_line_eq_bot rfl
  have hW := (grassmannPolarization hk).finrank_W_eq_of_finrank_eq_two_mul
    (by omega : Module.finrank ℂ (isotropySubspace n k) = 2 * l)
  rw [grassmannPolarization_W, finrank_isotropyPlus hk] at hW; omega

/-- The spin module `S = ⋀ 𝔭⁺` of `Cl(𝔭)`, wrapping
`ExteriorAlgebra ℂ (grassmannPolarization hk).W`. -/
def SpinModule {n k : ℕ} (hk : k ≤ n) : Type :=
  ExteriorAlgebra ℂ (grassmannPolarization hk).W

noncomputable instance instAddCommGroupSpinModule {n k : ℕ} (hk : k ≤ n) :
    AddCommGroup (SpinModule hk) :=
  inferInstanceAs (AddCommGroup (ExteriorAlgebra ℂ (grassmannPolarization hk).W))

noncomputable instance instModuleSpinModule {n k : ℕ} (hk : k ≤ n) :
    Module ℂ (SpinModule hk) :=
  inferInstanceAs (Module ℂ (ExteriorAlgebra ℂ (grassmannPolarization hk).W))

noncomputable instance instModuleFiniteSpinModule {n k : ℕ} (hk : k ≤ n) :
    Module.Finite ℂ (SpinModule hk) :=
  inferInstanceAs (Module.Finite ℂ (ExteriorAlgebra ℂ (grassmannPolarization hk).W))

noncomputable instance instModuleFreeSpinModule {n k : ℕ} (hk : k ≤ n) :
    Module.Free ℂ (SpinModule hk) :=
  inferInstanceAs (Module.Free ℂ (ExteriorAlgebra ℂ (grassmannPolarization hk).W))

/-- Canonical `ℂ`-linear identification `SpinModule hk ≃ₗ[ℂ] ⋀ (grassmannPolarization hk).W`. -/
noncomputable def spinModuleEquivExterior {n k : ℕ} (hk : k ≤ n) :
    SpinModule hk ≃ₗ[ℂ] ExteriorAlgebra ℂ (grassmannPolarization hk).W :=
  LinearEquiv.refl ℂ (ExteriorAlgebra ℂ (grassmannPolarization hk).W)

/-- Dimension of the spin module: `dim_ℂ S = 2 ^ (k (n - k))`. -/
@[simp] theorem finrank_spinModule {n k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (SpinModule hk) = 2 ^ (k * (n - k)) := by
  rw [(spinModuleEquivExterior hk).finrank_eq,
    (grassmannPolarization hk).finrank_exteriorAlgebra_W_of_finrank_eq_two_mul
      (finrank_isotropySubspace hk)]

/-- Even-dimensional Clifford algebra structure isomorphism `Cl(𝔭) ≃ₐ[ℂ] End_ℂ(S)`. -/
noncomputable def cliffordEquivEndSpin {n k : ℕ} (hk : k ≤ n) :
    CliffordAlgebra (isotropyQuadraticForm n k) ≃ₐ[ℂ] Module.End ℂ (SpinModule hk) :=
  ((grassmannPolarization hk).cliffordEquivEnd
    ((grassmannPolarization hk).even_finrank_of_line_eq_bot rfl)).trans
    (LinearEquiv.conjAlgEquiv ℂ (spinModuleEquivExterior hk).symm)

/-- Action of `cliffordEquivEndSpin` via `TauCeti.spinAction` across `spinModuleEquivExterior`. -/
theorem spinModuleEquivExterior_cliffordEquivEndSpin_apply {n k : ℕ} (hk : k ≤ n)
    (c : CliffordAlgebra (isotropyQuadraticForm n k)) (s : SpinModule hk) :
    spinModuleEquivExterior hk (cliffordEquivEndSpin hk c s) =
      TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk) c
        (spinModuleEquivExterior hk s) := by
  simp [cliffordEquivEndSpin]

/-! ### Homomorphism `α : U(𝔨) → Cl(𝔭)` and `Cl(𝔭)^𝔨 ≃ₐ[ℂ] End_𝔨(S)` (`(1.2)` `\eqref{alpha}`) -/

/-- Adjoint action of `X ∈ 𝔨` on `Y ∈ 𝔭` as an element of `𝔭`. -/
def isotropyBracket {n k : ℕ} (X : leviSubalgebra n k) (Y : isotropySubspace n k) :
    isotropySubspace n k :=
  ⟨⁅(X : Matrix (Fin n) (Fin n) ℂ), (Y : Matrix (Fin n) (Fin n) ℂ)⁆,
    (isSymmetricDecomposition_grassmann n k).lie_mem_right X.2 Y.2⟩

@[simp, grind =] theorem coe_isotropyBracket {n k : ℕ} (X : leviSubalgebra n k)
    (Y : isotropySubspace n k) :
    (isotropyBracket X Y : Matrix (Fin n) (Fin n) ℂ) =
      ⁅(X : Matrix (Fin n) (Fin n) ℂ), (Y : Matrix (Fin n) (Fin n) ℂ)⁆ := (rfl)

/-- Skew-adjointness of `ad_X` on `𝔭` with respect to `isotropyBilinForm`. -/
theorem isotropyBilinForm_isotropyBracket_left {n k : ℕ} (X : leviSubalgebra n k)
    (Y Z : isotropySubspace n k) :
    isotropyBilinForm n k (isotropyBracket X Y) Z =
      -isotropyBilinForm n k Y (isotropyBracket X Z) := by
  rw [isotropyBilinForm_apply, isotropyBilinForm_apply, coe_isotropyBracket, coe_isotropyBracket]
  have h := TauCeti.traceBilinForm_lieInvariant ℂ (Fin n) (X : Matrix (Fin n) (Fin n) ℂ)
    (Y : Matrix (Fin n) (Fin n) ℂ) (Z : Matrix (Fin n) (Fin n) ℂ)
  simpa only [TauCeti.traceBilinForm_apply] using h

/-- Skew-adjointness of `ad_X|_𝔭` as a Lie algebra homomorphism `𝔨 → 𝔰𝔬(𝔭)`. -/
noncomputable def isotropyAd (n k : ℕ) :
    leviSubalgebra n k →ₗ⁅ℂ⁆
      skewAdjointLieSubalgebra (QuadraticMap.polarBilin (isotropyQuadraticForm n k)) where
  toFun X :=
    ⟨{ toFun := isotropyBracket X
       map_add' := fun Y Z ↦ Subtype.ext (lie_add _ _ _)
       map_smul' := fun c Y ↦ Subtype.ext (lie_smul _ _ _) }, by
      change _ ∈ LinearMap.skewAdjointSubmodule _
      rw [LinearMap.mem_skewAdjointSubmodule]; intro Y Z
      change QuadraticMap.polarBilin (isotropyQuadraticForm n k) (isotropyBracket X Y) Z =
        QuadraticMap.polarBilin (isotropyQuadraticForm n k) Y (-isotropyBracket X Z)
      rw [polarBilin_isotropyQuadraticForm, map_neg]
      simp only [LinearMap.smul_apply, smul_eq_mul]
      rw [isotropyBilinForm_isotropyBracket_left]; ring⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext (add_lie _ _ _)
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ Subtype.ext (smul_lie _ _ _)
  map_lie' {X₁ X₂} := Subtype.ext <| LinearMap.ext fun Y ↦ Subtype.ext <| by
    change ⁅⁅(X₁ : Matrix (Fin n) (Fin n) ℂ), (X₂ : Matrix (Fin n) (Fin n) ℂ)⁆,
        (Y : Matrix (Fin n) (Fin n) ℂ)⁆ =
      ⁅(X₁ : Matrix (Fin n) (Fin n) ℂ),
        ⁅(X₂ : Matrix (Fin n) (Fin n) ℂ), (Y : Matrix (Fin n) (Fin n) ℂ)⁆⁆ -
      ⁅(X₂ : Matrix (Fin n) (Fin n) ℂ),
        ⁅(X₁ : Matrix (Fin n) (Fin n) ℂ), (Y : Matrix (Fin n) (Fin n) ℂ)⁆⁆
    rw [leibniz_lie, add_sub_cancel_right]

@[simp] theorem coe_isotropyAd_apply (n k : ℕ) (X : leviSubalgebra n k)
    (Y : isotropySubspace n k) :
    ((isotropyAd n k X : Module.End ℂ (isotropySubspace n k)) Y) = isotropyBracket X Y := (rfl)

/-- Lie algebra homomorphism `α : 𝔨 →ₗ⁅ℂ⁆ Cl(𝔭)` lifting `ad_X|_𝔭`. -/
noncomputable def alphaLie (n k : ℕ) :
    leviSubalgebra n k →ₗ⁅ℂ⁆ CliffordAlgebra (isotropyQuadraticForm n k) :=
  CliffordAlgebra.quadraticLift (isotropyQuadraticForm n k)
    (nondegenerate_isotropyQuadraticForm n k) (isotropyAd n k)

/-- Defining commutator property `[α(X), ι(Y)] = ι([X, Y])` for `X ∈ 𝔨` and `Y ∈ 𝔭`. -/
@[simp, grind =] theorem alphaLie_lie_ι (n k : ℕ) (X : leviSubalgebra n k)
    (Y : isotropySubspace n k) :
    ⁅alphaLie n k X, ι (isotropyQuadraticForm n k) Y⁆ =
      ι (isotropyQuadraticForm n k) (isotropyBracket X Y) :=
  CliffordAlgebra.quadraticLift_lie_ι (isotropyQuadraticForm n k)
    (nondegenerate_isotropyQuadraticForm n k) (isotropyAd n k) X Y

/-- `alphaLie` lands in the quadratic Lie subalgebra of `Cl(𝔭)`. -/
theorem alphaLie_mem_quadraticLieSubalgebra (n k : ℕ) (X : leviSubalgebra n k) :
    alphaLie n k X ∈ quadraticLieSubalgebra (isotropyQuadraticForm n k) :=
  CliffordAlgebra.quadraticLift_mem_quadraticLieSubalgebra (isotropyQuadraticForm n k)
    (nondegenerate_isotropyQuadraticForm n k) (isotropyAd n k) X

/-- Universal enveloping algebra homomorphism `α : U(𝔨) →ₐ[ℂ] Cl(𝔭)` induced by `alphaLie`. -/
noncomputable def alphaAlg (n k : ℕ) :
    UniversalEnvelopingAlgebra ℂ (leviSubalgebra n k) →ₐ[ℂ]
      CliffordAlgebra (isotropyQuadraticForm n k) :=
  UniversalEnvelopingAlgebra.lift ℂ (alphaLie n k)

/-- `alphaAlg` restricts on canonical Lie generators `ι(X)` to `alphaLie`. -/
@[grind =] theorem alphaAlg_ι (n k : ℕ) (X : leviSubalgebra n k) :
    alphaAlg n k (UniversalEnvelopingAlgebra.ι ℂ X) = alphaLie n k X :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ (alphaLie n k) X

private abbrev IsotropyIdx (n k : ℕ) :=
  {p : Fin n × Fin n // ¬ ((p.1 : ℕ) < k ↔ (p.2 : ℕ) < k)}

private def isotropyEntryEquiv (n k : ℕ) :
    (IsotropyIdx n k → ℂ) ≃ₗ[ℂ] isotropySubspace n k where
  toFun g := ⟨Matrix.of fun i j : Fin n ↦
    if h : ¬ ((i : ℕ) < k ↔ (j : ℕ) < k) then g ⟨(i, j), h⟩ else 0,
    by rw [mem_isotropySubspace_iff]; intro i j hij; simp [hij]⟩
  invFun X p := (X : Matrix (Fin n) (Fin n) ℂ) p.1.1 p.1.2
  left_inv g := by funext p; simp [p.2]
  right_inv X := by
    apply Subtype.ext; ext i j
    by_cases h : ¬ ((i : ℕ) < k ↔ (j : ℕ) < k)
    · simp [h]
    · push Not at h; simp [h, mem_isotropySubspace_iff.mp X.2 i j h]
  map_add' _ _ := by
    apply Subtype.ext; ext i j
    simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' _ _ := by
    apply Subtype.ext; ext i j
    simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
      RingHom.id_apply]
    split_ifs <;> simp

private noncomputable def isotropyStdBasis (n k : ℕ) :
    Module.Basis (IsotropyIdx n k) ℂ (isotropySubspace n k) :=
  (Pi.basisFun ℂ (IsotropyIdx n k)).map (isotropyEntryEquiv n k)

private theorem coe_isotropyStdBasis (n k : ℕ) (p : IsotropyIdx n k) :
    ((isotropyStdBasis n k p : isotropySubspace n k) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.single p.1.1 p.1.2 1 := by
  ext i j
  simp only [isotropyStdBasis, Module.Basis.map_apply, Pi.basisFun_apply, isotropyEntryEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.single]
  by_cases h : ¬ ((i : ℕ) < k ↔ (j : ℕ) < k)
  · rw [dite_eq_left h]
    by_cases hp : (⟨(i, j), h⟩ : IsotropyIdx n k) = p
    · have hv := congrArg Subtype.val hp
      simp [hp, (Prod.mk.inj hv).1.symm, (Prod.mk.inj hv).2.symm]
    · have hne : ¬ (p.1.1 = i ∧ p.1.2 = j) := by
        rintro ⟨h1, h2⟩; exact hp (Subtype.ext (Prod.ext h1.symm h2.symm))
      rw [Pi.single_eq_of_ne hp, ite_eq_right hne]
  · have hne : ¬ (p.1.1 = i ∧ p.1.2 = j) := by rintro ⟨rfl, rfl⟩; exact p.2 (by simpa using h)
    rw [dite_eq_right h, ite_eq_right hne]

private theorem trace_isotropyAd_eq_zero (n k : ℕ) (X : leviSubalgebra n k) :
    LinearMap.trace ℂ (isotropySubspace n k)
      (isotropyAd n k X : Module.End ℂ (isotropySubspace n k)) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (isotropyStdBasis n k), Matrix.trace]
  have hdiag (p : IsotropyIdx n k) :
      LinearMap.toMatrix (isotropyStdBasis n k) (isotropyStdBasis n k)
          (isotropyAd n k X : Module.End ℂ (isotropySubspace n k)) p p =
        (X : Matrix (Fin n) (Fin n) ℂ) p.1.1 p.1.1 -
          (X : Matrix (Fin n) (Fin n) ℂ) p.1.2 p.1.2 := by
    rw [LinearMap.toMatrix_apply, coe_isotropyAd_apply]
    change ⁅(X : Matrix (Fin n) (Fin n) ℂ),
      ((isotropyStdBasis n k p : isotropySubspace n k) : Matrix (Fin n) (Fin n) ℂ)⁆
      p.1.1 p.1.2 = _
    rw [coe_isotropyStdBasis, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single p.1.1, Finset.sum_eq_single p.1.2]
    · simp
    · intro l _ hl; simp [Matrix.single, Ne.symm hl]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro l _ hl; simp [Matrix.single, Ne.symm hl]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  simp_rw [Matrix.diag_apply, hdiag, Finset.sum_sub_distrib, sub_eq_zero]
  let swapIdx : IsotropyIdx n k ≃ IsotropyIdx n k :=
    { toFun := fun p ↦ ⟨(p.1.2, p.1.1), fun h ↦ p.2 h.symm⟩
      invFun := fun p ↦ ⟨(p.1.2, p.1.1), fun h ↦ p.2 h.symm⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (swapIdx.sum_comp fun p : IsotropyIdx n k ↦
    (X : Matrix (Fin n) (Fin n) ℂ) p.1.1 p.1.1).symm

/-- Dual-basis formula `α(X) = (1 / 4) ∑ᵢ ι([X, bᵢ]) ι(dᵢ)` for any basis `b` of `𝔭` and
`B`-dual basis `d` satisfying `B(bᵢ, dⱼ) = δᵢⱼ`. -/
theorem alphaLie_eq_quarter_sum_mul_dualBasis {n k : ℕ} {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (b d : Module.Basis ι' ℂ (isotropySubspace n k))
    (hbd : ∀ i j : ι', isotropyBilinForm n k (b i) (d j) = if i = j then 1 else 0)
    (X : leviSubalgebra n k) :
    alphaLie n k X =
      (1 / 4 : ℂ) • ∑ i : ι',
        ι (isotropyQuadraticForm n k) (isotropyBracket X (b i)) *
          ι (isotropyQuadraticForm n k) (d i) := by
  let Q := isotropyQuadraticForm n k
  have hrepr_b (Y : isotropySubspace n k) (i : ι') :
      isotropyBilinForm n k Y (d i) = b.repr Y i := by
    conv_lhs => rw [← b.sum_repr Y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hbd, smul_eq_mul,
      mul_ite, mul_one, mul_zero]; simp
  have hrepr_d (Y : isotropySubspace n k) (i : ι') :
      isotropyBilinForm n k (b i) Y = d.repr Y i := by
    conv_lhs => rw [← d.sum_repr Y]
    simp only [map_sum, map_smul, hbd, smul_eq_mul, mul_ite, mul_one, mul_zero]; simp
  have htr : ∑ i : ι', isotropyBilinForm n k (isotropyBracket X (b i)) (d i) = 0 := by
    have h1 : ∑ i : ι', isotropyBilinForm n k (isotropyBracket X (b i)) (d i) =
        LinearMap.trace ℂ (isotropySubspace n k)
          (isotropyAd n k X : Module.End ℂ (isotropySubspace n k)) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, coe_isotropyAd_apply, hrepr_b]
    exact h1.trans (trace_isotropyAd_eq_zero n k X)
  have hbiv : ∑ i : ι', ι Q (isotropyBracket X (b i)) * ι Q (d i) =
      ∑ i : ι', bivector Q (isotropyBracket X (b i)) (d i) := by
    have hstep (i : ι') : ι Q (isotropyBracket X (b i)) * ι Q (d i) =
        bivector Q (isotropyBracket X (b i)) (d i) +
          (⅟(2 : ℂ)) • algebraMap ℂ (CliffordAlgebra Q)
            (2 * isotropyBilinForm n k (isotropyBracket X (b i)) (d i)) := by
      rw [ι_mul_ι_eq_bivector_add, polar_isotropyQuadraticForm]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [← Finset.smul_sum, ← map_sum, ← Finset.mul_sum, htr, mul_zero, map_zero,
      smul_zero, add_zero]
  rw [hbiv]
  let rhs : quadraticLieSubalgebra Q :=
    ⟨(1 / 4 : ℂ) • ∑ i : ι', bivector Q (isotropyBracket X (b i)) (d i),
      (quadraticLieSubalgebra Q).smul_mem _ <|
        (quadraticLieSubalgebra Q).sum_mem fun i _ ↦ bivector_mem_quadraticLieSubalgebra Q _ _⟩
  have hext : (⟨alphaLie n k X, alphaLie_mem_quadraticLieSubalgebra n k X⟩ :
      quadraticLieSubalgebra Q) = rhs := by
    apply quadraticLieSubalgebra_ext Q (nondegenerate_isotropyQuadraticForm n k); intro Y
    change ⁅alphaLie n k X, ι Q Y⁆ =
      ⁅(1 / 4 : ℂ) • ∑ i : ι', bivector Q (isotropyBracket X (b i)) (d i), ι Q Y⁆
    rw [alphaLie_lie_ι, smul_lie, sum_lie]
    have hbiv_lie (i : ι') : ⁅bivector Q (isotropyBracket X (b i)) (d i), ι Q Y⁆ =
        ι Q ((2 * isotropyBilinForm n k (d i) Y) • isotropyBracket X (b i) -
          (2 * isotropyBilinForm n k (isotropyBracket X (b i)) Y) • d i) := by
      rw [bivector_lie_ι, polar_isotropyQuadraticForm, polar_isotropyQuadraticForm]
    simp_rw [hbiv_lie]; rw [← map_sum, ← map_smul]; congr 1
    have hsum1 : ∑ i : ι', (2 * isotropyBilinForm n k (d i) Y) • isotropyBracket X (b i) =
        (2 : ℂ) • isotropyBracket X Y := by
      simp_rw [isotropyBilinForm_comm n k (d _) Y, hrepr_b Y, mul_smul, ← Finset.smul_sum]; congr 1
      have hlin : ∀ Z : isotropySubspace n k,
          isotropyBracket X Z = (isotropyAd n k X : Module.End ℂ _) Z := fun _ ↦ rfl
      simp_rw [hlin, ← map_smul, ← map_sum, b.sum_repr]
    have hsum2 : ∑ i : ι', (2 * isotropyBilinForm n k (isotropyBracket X (b i)) Y) • d i =
        -((2 : ℂ) • isotropyBracket X Y) := by
      have hterm : ∀ i : ι', (2 * isotropyBilinForm n k (isotropyBracket X (b i)) Y) • d i =
          -((2 : ℂ) • (d.repr (isotropyBracket X Y) i • d i)) := fun i ↦ by
        rw [isotropyBilinForm_isotropyBracket_left, hrepr_d (isotropyBracket X Y), mul_neg,
          ← mul_smul (2 : ℂ) (d.repr (isotropyBracket X Y) i) (d i), ← neg_smul]
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.smul_sum, d.sum_repr]
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hsum1, hsum2, neg_neg, ← add_smul, smul_smul]
    have hnum : (1 / 4 : ℂ) * ((2 : ℂ) + 2) = 1 := by norm_num
    rw [hnum, one_smul]
  exact congrArg Subtype.val hext

/-- Every `α(X)` (`X ∈ 𝔨`) has Clifford filtration degree at most `2`. -/
theorem alphaLie_mem_filtration_two (n k : ℕ) (X : leviSubalgebra n k) :
    alphaLie n k X ∈ CliffordAlgebra.filtration (isotropyQuadraticForm n k) 2 := by
  let swapIdx : IsotropyIdx n k ≃ IsotropyIdx n k :=
    { toFun := fun p ↦ ⟨(p.1.2, p.1.1), fun h ↦ p.2 h.symm⟩
      invFun := fun p ↦ ⟨(p.1.2, p.1.1), fun h ↦ p.2 h.symm⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hbd (p q : IsotropyIdx n k) :
      isotropyBilinForm n k (isotropyStdBasis n k p)
          ((isotropyStdBasis n k).reindex swapIdx q) =
        if p = q then 1 else 0 := by
    rw [Module.Basis.reindex_apply, isotropyBilinForm_apply, coe_isotropyStdBasis,
      coe_isotropyStdBasis, Matrix.trace_single_mul, one_smul]
    rcases p with ⟨⟨i₁, j₁⟩, hp⟩; rcases q with ⟨⟨i₂, j₂⟩, hq⟩
    simp only [swapIdx, Equiv.coe_fn_symm_mk, Subtype.mk.injEq, Prod.mk.injEq, Matrix.single]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj, eq_comm]
  rw [alphaLie_eq_quarter_sum_mul_dualBasis (isotropyStdBasis n k)
    ((isotropyStdBasis n k).reindex swapIdx) hbd X]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ ↦
    CliffordAlgebra.ι_mul_ι_mem_filtration_two _ _ _)

/-- `alphaAlg` doubles filtration degrees: `α(U_d(𝔨)) ⊆ F_{2d}(Cl(𝔭))`. -/
theorem alphaAlg_mem_filtration_two_mul {n k d : ℕ}
    {u : UniversalEnvelopingAlgebra ℂ (leviSubalgebra n k)}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ (leviSubalgebra n k) d) :
    alphaAlg n k u ∈ CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d) := by
  have hle : TauCeti.UniversalEnvelopingAlgebra.pbwFiltration ℂ (leviSubalgebra n k) d ≤
      (CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * d)).comap
        (alphaAlg n k).toLinearMap := by
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_le_iff]
    intro l hl; rw [Submodule.mem_comap, AlgHom.toLinearMap_apply]
    suffices hword : ∀ m : List (leviSubalgebra n k),
        alphaAlg n k (m.map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod ∈
          CliffordAlgebra.filtration (isotropyQuadraticForm n k) (2 * m.length) from
      CliffordAlgebra.filtration_mono _ (Nat.mul_le_mul_left 2 hl) (hword l)
    intro m; induction m with
    | nil =>
      have h1 : (1 : CliffordAlgebra (isotropyQuadraticForm n k)) = algebraMap ℂ _ 1 :=
        (map_one _).symm
      simp only [List.map_nil, List.prod_nil, map_one, List.length_nil, Nat.mul_zero]
      rw [h1]; exact CliffordAlgebra.algebraMap_mem_filtration _ 1 0
    | cons X m ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, alphaAlg_ι, List.length_cons,
        Nat.mul_add, Nat.mul_one, Nat.add_comm (2 * m.length) 2]
      exact CliffordAlgebra.mul_mem_filtration _ (alphaLie_mem_filtration_two n k X) ih
  exact hle hu

/-- Subalgebra `Cl(𝔭)^𝔨 ⊆ Cl(𝔭)` of elements commuting with `α(𝔨)`. -/
def cliffordInvariants (n k : ℕ) :
    Subalgebra ℂ (CliffordAlgebra (isotropyQuadraticForm n k)) where
  carrier := {c | ∀ X : leviSubalgebra n k, alphaLie n k X * c = c * alphaLie n k X}
  mul_mem' {a b} ha hb X := by rw [← mul_assoc, ha X, mul_assoc, hb X, ← mul_assoc]
  one_mem' X := by rw [mul_one, one_mul]
  add_mem' {a b} ha hb X := by rw [mul_add, add_mul, ha X, hb X]
  zero_mem' X := by rw [mul_zero, zero_mul]
  algebraMap_mem' r X := (Algebra.commutes r (alphaLie n k X)).symm

@[simp, grind =] theorem mem_cliffordInvariants_iff {n k : ℕ}
    {c : CliffordAlgebra (isotropyQuadraticForm n k)} :
    c ∈ cliffordInvariants n k ↔
      ∀ X : leviSubalgebra n k, alphaLie n k X * c = c * alphaLie n k X := Iff.rfl

/-- Commutator characterization of `cliffordInvariants`: `[α(X), c] = 0` for all `X ∈ 𝔨`. -/
theorem mem_cliffordInvariants_iff_lie_eq_zero {n k : ℕ}
    {c : CliffordAlgebra (isotropyQuadraticForm n k)} :
    c ∈ cliffordInvariants n k ↔ ∀ X : leviSubalgebra n k, ⁅alphaLie n k X, c⁆ = 0 := by
  simp only [mem_cliffordInvariants_iff, Ring.lie_def, sub_eq_zero]

/-- Enveloping-algebra characterization of `cliffordInvariants`: `α(u) c = c α(u)` for all
`u ∈ U(𝔨)`. -/
theorem mem_cliffordInvariants_iff_commute_alphaAlg {n k : ℕ}
    {c : CliffordAlgebra (isotropyQuadraticForm n k)} :
    c ∈ cliffordInvariants n k ↔
      ∀ u : UniversalEnvelopingAlgebra ℂ (leviSubalgebra n k),
        alphaAlg n k u * c = c * alphaAlg n k u := by
  refine ⟨fun hc u ↦ ?_, fun h X ↦ by
    have hX := h (UniversalEnvelopingAlgebra.ι ℂ X); rwa [alphaAlg_ι] at hX⟩
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι X => rw [alphaAlg_ι]; exact hc X
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r c
  | add _ _ ihx ihy => rw [map_add, add_mul, mul_add, ihx, ihy]
  | mul _ _ ihx ihy => rw [map_mul, mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]

/-- Lie representation of `𝔨` on `SpinModule hk` via `cliffordEquivEndSpin hk ∘ alphaLie n k`. -/
noncomputable def spinLieRep {n k : ℕ} (hk : k ≤ n) :
    leviSubalgebra n k →ₗ⁅ℂ⁆ Module.End ℂ (SpinModule hk) :=
  (cliffordEquivEndSpin hk).toAlgHom.toLieHom.comp (alphaLie n k)

noncomputable instance instLieRingModuleSpinModule {n k : ℕ} (hk : k ≤ n) :
    LieRingModule (leviSubalgebra n k) (SpinModule hk) :=
  LieRingModule.compLieHom _ (spinLieRep hk)

noncomputable instance instLieModuleSpinModule {n k : ℕ} (hk : k ≤ n) :
    LieModule ℂ (leviSubalgebra n k) (SpinModule hk) :=
  LieModule.compLieHom _ (spinLieRep hk)

/-- Defining formula for the `𝔨`-action on `SpinModule hk`: `⁅X, s⁆ = α(X) · s`. -/
@[simp, grind =] theorem lie_spinModule_def {n k : ℕ} (hk : k ≤ n)
    (X : leviSubalgebra n k) (s : SpinModule hk) :
    ⁅X, s⁆ = cliffordEquivEndSpin hk (alphaLie n k X) s := (rfl)

/-- The universal enveloping algebra representation of `U(𝔨)` on `SpinModule hk` factors as
`cliffordEquivEndSpin hk ∘ alphaAlg n k`. -/
@[simp, grind =] theorem representation_spinModule_eq {n k : ℕ} (hk : k ≤ n)
    (u : UniversalEnvelopingAlgebra ℂ (leviSubalgebra n k)) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (leviSubalgebra n k) (SpinModule hk) u =
      cliffordEquivEndSpin hk (alphaAlg n k u) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι X =>
    ext s
    rw [TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply, alphaAlg_ι, lie_spinModule_def]
  | algebraMap _ => rw [AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes]
  | add _ _ ihx ihy => rw [map_add, map_add, map_add, ihx, ihy]
  | mul _ _ ihx ihy => rw [map_mul, map_mul, map_mul, ihx, ihy]

/-- Subalgebra `End_𝔨(S) ⊆ End_ℂ(S)` of `𝔨`-intertwining endomorphisms of `SpinModule hk`. -/
def spinLieEnd {n k : ℕ} (hk : k ≤ n) : Subalgebra ℂ (Module.End ℂ (SpinModule hk)) where
  carrier := {f | ∀ (X : leviSubalgebra n k) (v : SpinModule hk), f ⁅X, v⁆ = ⁅X, f v⁆}
  mul_mem' {f g} hf hg X v := by rw [mul_apply_eq_comp, mul_apply_eq_comp, hg X v, hf X (g v)]
  one_mem' _ _ := rfl
  add_mem' {f g} hf hg X v := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hf X v, hg X v, lie_add]
  zero_mem' _ _ := by rw [LinearMap.zero_apply, LinearMap.zero_apply, lie_zero]
  algebraMap_mem' _ _ _ := by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, one_apply_eq_self, lie_smul]

@[simp, grind =] theorem mem_spinLieEnd_iff {n k : ℕ} {hk : k ≤ n}
    {f : Module.End ℂ (SpinModule hk)} :
    f ∈ spinLieEnd hk ↔ ∀ (X : leviSubalgebra n k) (v : SpinModule hk), f ⁅X, v⁆ = ⁅X, f v⁆ :=
  Iff.rfl

/-- `ℂ`-linear equivalence between `spinLieEnd hk` and bundled `LieModuleHom` endomorphisms of
`SpinModule hk`. -/
def spinLieEndLinearEquivHom {n k : ℕ} (hk : k ≤ n) :
    spinLieEnd hk ≃ₗ[ℂ] (SpinModule hk →ₗ⁅ℂ, leviSubalgebra n k⁆ SpinModule hk) where
  toFun f := { toLinearMap := f.1, map_lie' := fun {X v} ↦ f.2 X v }
  invFun g := ⟨g.toLinearMap, fun X v ↦ g.map_lie (x := X) (m := v)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem coe_spinLieEndLinearEquivHom_symm_apply {n k : ℕ} (hk : k ≤ n)
    (g : SpinModule hk →ₗ⁅ℂ,leviSubalgebra n k⁆ SpinModule hk) (x : SpinModule hk) :
    ((spinLieEndLinearEquivHom hk).symm g : Module.End ℂ (SpinModule hk)) x = g x := by
  rfl

/-- Restriction of `cliffordEquivEndSpin hk` to an algebra isomorphism
`Cl(𝔭)^𝔨 ≃ₐ[ℂ] End_𝔨(S)`. -/
noncomputable def cliffordInvariantsEquivEnd {n k : ℕ} (hk : k ≤ n) :
    cliffordInvariants n k ≃ₐ[ℂ] spinLieEnd hk where
  toFun c :=
    ⟨cliffordEquivEndSpin hk c.1, fun X v ↦ by
      rw [lie_spinModule_def, lie_spinModule_def, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
        ← map_mul, ← map_mul, c.2 X]⟩
  invFun f :=
    ⟨(cliffordEquivEndSpin hk).symm f.1, fun X ↦ by
      apply (cliffordEquivEndSpin hk).injective
      rw [map_mul, map_mul, (cliffordEquivEndSpin hk).apply_symm_apply]
      ext v; exact (f.2 X v).symm⟩
  left_inv c := Subtype.ext ((cliffordEquivEndSpin hk).symm_apply_apply c.1)
  right_inv f := Subtype.ext ((cliffordEquivEndSpin hk).apply_symm_apply f.1)
  map_mul' a b := Subtype.ext (map_mul (cliffordEquivEndSpin hk) a.1 b.1)
  map_add' a b := Subtype.ext (map_add (cliffordEquivEndSpin hk) a.1 b.1)
  commutes' r := Subtype.ext ((cliffordEquivEndSpin hk).commutes r)

@[simp, grind =] theorem coe_cliffordInvariantsEquivEnd_apply {n k : ℕ} (hk : k ≤ n)
    (c : cliffordInvariants n k) :
    (cliffordInvariantsEquivEnd hk c : Module.End ℂ (SpinModule hk)) =
      cliffordEquivEndSpin hk c.1 := (rfl)

end Papers.arxiv_2411_11663
