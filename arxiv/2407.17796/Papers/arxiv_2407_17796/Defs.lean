module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali K. Srinivasan, "Eigenbasis for a
   weighted adjacency matrix associated with the projective geometry $B_q(n)$",
   arXiv:2407.17796, https://arxiv.org/abs/2407.17796. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for the Weighted Adjacency Matrix of $B_q(n)$

Defines the projective geometry $B_q(n)$ of subspaces of $\mathbb{F}_q^n$, its graded layers
$B_q(n, k)$, the Galois number $G_q(n)$, Terwilliger's weighted adjacency matrix $A_n$ and dual
adjacency matrix $A_n^*$, the up/down/projection operators $U_n, D_n, I_{n,k}$ on
$\mathbb{C}[B_q(n)]$, Kemp's probability distribution $\pi$ and weighted Hermitian inner product
$\langle \cdot, \cdot \rangle_\pi$, the tree-indexed eigenbasis label set $\mathcal{E}_q(n)$, and
diagonal symmetrization of $A_n$.

## Main declarations

- `ProjGeomLevel`, `galoisNumber`: $k$-dimensional subspaces $B_q(n, k)$ and $G_q(n)$.
- `weightedAdjReal`, `weightedAdjMatrix`, `dualAdjReal`, `dualAdjMatrix`: Terwilliger's weighted
  adjacency matrix $A_n$ and dual adjacency matrix $A_n^*$.
- `symmDiagMatrix`, `isSymm_symmDiagMatrix_mul_weightedAdjReal_mul_inv`: diagonal similarity
  $D_n A_n D_n^{-1}$ and its symmetry.
- `projOp`, `upLevelOp`, `upOp`, `downLevelOp`, `downOp`, `adjOp`, `dualAdjOp`,
  `adjOp_eq_sum_operators`: linear operators on $\mathbb{C}[B_q(n)]$ and decomposition of
  $\mathcal{A}_n$.
- `kempNorm`, `kempWeight`, `kempInner`, `kempInner_adjOp_left`: Kemp's weight $\pi(X)$,
  weighted inner product $\langle u, v \rangle_\pi$, and self-adjointness of $\mathcal{A}_n$.
- `eigenval`, `strictAntiOn_eigenval`, `eigenspaceA`: eigenvalues
  $(\varphi q^{n-k} - q^k) / (q - 1)$ and eigenspaces $E_n(k)$.
- `NontrivialChar`, `EigenIndex`, `nonzeroCount`, `EigenIndexLevel`: inductive indexing set
  $\mathcal{E}_q(n)$ and weight function $N(\alpha)$.

## Source correspondence

Source: `main.tex` (`arXiv:2407.17796v1`):
- Section 1: `ProjGeomLevel`, `galoisNumber`, `weightedAdjReal`,
  `weightedAdjMatrix`, `dualAdjReal`, `dualAdjMatrix`, `kempNorm`, `kempWeight`, `kempInner`,
  `NontrivialChar`, `EigenIndex`, `nonzeroCount`, `EigenIndexLevel`.
- Section 2 (`\label{lem:2.1}` / Lemma 2.1): `symmDiagMatrix`,
  `isSymm_symmDiagMatrix_mul_weightedAdjReal_mul_inv`, `kempInner_adjOp_left`, `projOp`,
  `upLevelOp`, `upOp`, `downLevelOp`, `downOp`, `adjOp`, `dualAdjOp`, `adjOp_eq_sum_operators`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17796

open scoped BigOperators

/-- Scoped `Fintype` instance on subspaces of $\mathbb{F}_q^n$ over a finite field. -/
noncomputable scoped instance instFintypeSubmoduleFin
    (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (Submodule F (Fin n → F)) := by
  classical
  exact Fintype.ofInjective
    (fun X : Submodule F (Fin n → F) ↦ fun v : Fin n → F ↦ decide (v ∈ X))
    fun X Y h ↦ by
      ext v
      have hv := congrFun h v
      simpa using hv

open scoped Papers.arxiv_2407_17796

section Galois

/-- The set $B_q(n, k)$ of $k$-dimensional subspaces of $\mathbb{F}_q^n$. -/
abbrev ProjGeomLevel (F : Type*) [Field F] (n k : ℕ) : Type _ :=
  {X : Submodule F (Fin n → F) // Module.finrank F X = k}

/-- The Galois number $G_q(n) = \sum_{k=0}^n \binom{n}{k}_q$ counting all subspaces of
$\mathbb{F}_q^n$. -/
def galoisNumber (F : Type*) [Fintype F] (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom (Fintype.card F) n k

lemma galoisNumber_def (F : Type*) [Fintype F] (n : ℕ) :
    galoisNumber F n = ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom (Fintype.card F) n k := rfl

@[simp, grind =] lemma galoisNumber_zero (F : Type*) [Fintype F] : galoisNumber F 0 = 1 := by
  simp [galoisNumber_def]

@[simp, grind =] lemma galoisNumber_one (F : Type*) [Fintype F] : galoisNumber F 1 = 2 := by
  simp [galoisNumber_def, Finset.sum_range_succ]

end Galois

section GeometryAndMatrices

variable (F : Type*) [Field F] [Fintype F]

/-- The real weighted adjacency matrix $A_n$ associated with $B_q(n)$ and parameter $\varphi$. -/
noncomputable def weightedAdjReal (n : ℕ) (φ : ℝ) :
    Matrix (Submodule F (Fin n → F)) (Submodule F (Fin n → F)) ℝ := by
  classical
  exact fun X Y ↦
    if Y ≤ X ∧ Module.finrank F X = Module.finrank F Y + 1 then 1
    else if X ≤ Y ∧ Module.finrank F Y = Module.finrank F X + 1 then
      φ * (Fintype.card F : ℝ) ^ Module.finrank F X
    else if X = Y then
      (φ - 1) / ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ Module.finrank F X
    else 0

lemma weightedAdjReal_def (n : ℕ) (φ : ℝ) (X Y : Submodule F (Fin n → F)) :
    weightedAdjReal F n φ X Y = by
      classical
      exact if Y ≤ X ∧ Module.finrank F X = Module.finrank F Y + 1 then 1
      else if X ≤ Y ∧ Module.finrank F Y = Module.finrank F X + 1 then
        φ * (Fintype.card F : ℝ) ^ Module.finrank F X
      else if X = Y then
        (φ - 1) / ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ Module.finrank F X
      else 0 := rfl

lemma weightedAdjReal_of_cov_left {n : ℕ} (φ : ℝ) {X Y : Submodule F (Fin n → F)}
    (hYX : Y ≤ X) (hdim : Module.finrank F X = Module.finrank F Y + 1) :
    weightedAdjReal F n φ X Y = 1 := by
  classical
  have h : Y ≤ X ∧ Module.finrank F X = Module.finrank F Y + 1 := ⟨hYX, hdim⟩
  simp [weightedAdjReal, h]

lemma weightedAdjReal_of_cov_right {n : ℕ} (φ : ℝ) {X Y : Submodule F (Fin n → F)}
    (hXY : X ≤ Y) (hdim : Module.finrank F Y = Module.finrank F X + 1) :
    weightedAdjReal F n φ X Y = φ * (Fintype.card F : ℝ) ^ Module.finrank F X := by
  classical
  have h2 : X ≤ Y ∧ Module.finrank F Y = Module.finrank F X + 1 := ⟨hXY, hdim⟩
  simp [weightedAdjReal, h2]
  omega

@[simp, grind =] lemma weightedAdjReal_self (n : ℕ) (φ : ℝ) (X : Submodule F (Fin n → F)) :
    weightedAdjReal F n φ X X =
      (φ - 1) / ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ Module.finrank F X := by
  classical
  simp [weightedAdjReal]

lemma weightedAdjReal_of_unrelated {n : ℕ} (φ : ℝ) {X Y : Submodule F (Fin n → F)}
    (h1 : ¬ (Y ≤ X ∧ Module.finrank F X = Module.finrank F Y + 1))
    (h2 : ¬ (X ≤ Y ∧ Module.finrank F Y = Module.finrank F X + 1))
    (h3 : X ≠ Y) :
    weightedAdjReal F n φ X Y = 0 := by
  classical
  simp [weightedAdjReal, h1, h2, h3]

/-- The complex weighted adjacency matrix $A_n$ over $\mathbb{C}$. -/
noncomputable def weightedAdjMatrix (n : ℕ) (φ : ℝ) :
    Matrix (Submodule F (Fin n → F)) (Submodule F (Fin n → F)) ℂ :=
  (weightedAdjReal F n φ).map Complex.ofReal

@[simp, grind =] lemma weightedAdjMatrix_apply (n : ℕ) (φ : ℝ)
    (X Y : Submodule F (Fin n → F)) :
    weightedAdjMatrix F n φ X Y = (weightedAdjReal F n φ X Y : ℂ) := rfl

/-- The diagonal matrix $D_n$ with entries $\sqrt{\varphi^{\dim X} q^{\binom{\dim X}{2}}}$. -/
noncomputable def symmDiagMatrix (n : ℕ) (φ : ℝ) :
    Matrix (Submodule F (Fin n → F)) (Submodule F (Fin n → F)) ℝ :=
  Matrix.diagonal fun X ↦
    Real.sqrt (φ ^ Module.finrank F X * (Fintype.card F : ℝ) ^ (Module.finrank F X).choose 2)

lemma symmDiagMatrix_diag_pos {n : ℕ} {φ : ℝ} (hφ : 0 < φ) (X : Submodule F (Fin n → F)) :
    0 < Real.sqrt (φ ^ Module.finrank F X *
      (Fintype.card F : ℝ) ^ (Module.finrank F X).choose 2) := by
  refine Real.sqrt_pos.mpr (mul_pos (pow_pos hφ _) (pow_pos ?_ _))
  exact Nat.cast_pos.mpr Fintype.card_pos

/-- The diagonal matrix $D_n^{-1}$ with entries
$(\sqrt{\varphi^{\dim X} q^{\binom{\dim X}{2}}})^{-1}$. -/
noncomputable def symmDiagInvMatrix (n : ℕ) (φ : ℝ) :
    Matrix (Submodule F (Fin n → F)) (Submodule F (Fin n → F)) ℝ :=
  Matrix.diagonal fun X ↦
    (Real.sqrt (φ ^ Module.finrank F X *
      (Fintype.card F : ℝ) ^ (Module.finrank F X).choose 2))⁻¹

lemma symmDiagMatrix_mul_inv {n : ℕ} {φ : ℝ} (hφ : 0 < φ) :
    symmDiagMatrix F n φ * symmDiagInvMatrix F n φ = 1 := by
  classical
  ext X Y
  simp only [symmDiagMatrix, symmDiagInvMatrix, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hXY : X = Y
  · subst hXY
    rw [Matrix.diagonal_apply_eq, mul_inv_cancel₀ (symmDiagMatrix_diag_pos F hφ X).ne']
    simp
  · rw [Matrix.diagonal_apply_ne _ hXY]
    simp [hXY]

lemma inv_mul_symmDiagMatrix {n : ℕ} {φ : ℝ} (hφ : 0 < φ) :
    symmDiagInvMatrix F n φ * symmDiagMatrix F n φ = 1 := by
  classical
  ext X Y
  simp only [symmDiagMatrix, symmDiagInvMatrix, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hXY : X = Y
  · subst hXY
    rw [Matrix.diagonal_apply_eq, inv_mul_cancel₀ (symmDiagMatrix_diag_pos F hφ X).ne']
    simp
  · rw [Matrix.diagonal_apply_ne _ hXY]
    simp [hXY]

lemma isUnit_symmDiagMatrix {n : ℕ} {φ : ℝ} (hφ : 0 < φ) :
    IsUnit (symmDiagMatrix F n φ) :=
  ⟨⟨symmDiagMatrix F n φ, symmDiagInvMatrix F n φ,
    symmDiagMatrix_mul_inv F hφ, inv_mul_symmDiagMatrix F hφ⟩, rfl⟩

private lemma choose_two_succ_nat (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  simp [Nat.choose_succ_succ, add_comm]

private lemma symm_entry_aux {q φ : ℝ} (hq : 0 < q) (hφ : 0 < φ) (k : ℕ) :
    Real.sqrt (φ ^ k * q ^ k.choose 2) * (φ * q ^ k) *
      (Real.sqrt (φ ^ (k + 1) * q ^ (k + 1).choose 2))⁻¹ =
    Real.sqrt (φ * q ^ k) := by
  have ha : 0 < φ ^ k * q ^ k.choose 2 := mul_pos (pow_pos hφ k) (pow_pos hq _)
  have hb : 0 < φ ^ (k + 1) * q ^ (k + 1).choose 2 := mul_pos (pow_pos hφ _) (pow_pos hq _)
  have hc : 0 < φ * q ^ k := mul_pos hφ (pow_pos hq k)
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq hc.le (by positivity)]
  have h1 : (Real.sqrt (φ ^ k * q ^ k.choose 2)) ^ 2 = φ ^ k * q ^ k.choose 2 :=
    Real.sq_sqrt ha.le
  have h2 : (Real.sqrt (φ ^ (k + 1) * q ^ (k + 1).choose 2)) ^ 2 =
      φ ^ (k + 1) * q ^ (k + 1).choose 2 := Real.sq_sqrt hb.le
  have hsq :
      (Real.sqrt (φ ^ k * q ^ k.choose 2) * (φ * q ^ k) *
        (Real.sqrt (φ ^ (k + 1) * q ^ (k + 1).choose 2))⁻¹) ^ 2 =
      (Real.sqrt (φ ^ k * q ^ k.choose 2)) ^ 2 * (φ * q ^ k) ^ 2 *
        ((Real.sqrt (φ ^ (k + 1) * q ^ (k + 1).choose 2)) ^ 2)⁻¹ := by
    rw [mul_pow, mul_pow, inv_pow]
  rw [hsq, h1, h2, choose_two_succ_nat, pow_succ, pow_add, add_comm (k.choose 2) k, pow_add]
  have hne1 : φ ≠ 0 := hφ.ne'
  have hne2 : q ≠ 0 := hq.ne'
  field_simp

private lemma symm_entry_aux' {q φ : ℝ} (hq : 0 < q) (hφ : 0 < φ) (k : ℕ) :
    Real.sqrt (φ ^ (k + 1) * q ^ (k + 1).choose 2) *
      (Real.sqrt (φ ^ k * q ^ k.choose 2))⁻¹ =
    Real.sqrt (φ * q ^ k) := by
  have ha : 0 < φ ^ k * q ^ k.choose 2 := mul_pos (pow_pos hφ k) (pow_pos hq _)
  have hb : 0 < φ ^ (k + 1) * q ^ (k + 1).choose 2 := mul_pos (pow_pos hφ _) (pow_pos hq _)
  have hc : 0 < φ * q ^ k := mul_pos hφ (pow_pos hq k)
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq hc.le (by positivity)]
  have h1 : (Real.sqrt (φ ^ k * q ^ k.choose 2)) ^ 2 = φ ^ k * q ^ k.choose 2 :=
    Real.sq_sqrt ha.le
  have h2 : (Real.sqrt (φ ^ (k + 1) * q ^ (k + 1).choose 2)) ^ 2 =
      φ ^ (k + 1) * q ^ (k + 1).choose 2 := Real.sq_sqrt hb.le
  have hsq :
      (Real.sqrt (φ ^ (k + 1) * q ^ (k + 1).choose 2) *
        (Real.sqrt (φ ^ k * q ^ k.choose 2))⁻¹) ^ 2 =
      (Real.sqrt (φ ^ (k + 1) * q ^ (k + 1).choose 2)) ^ 2 *
        ((Real.sqrt (φ ^ k * q ^ k.choose 2)) ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow]
  rw [hsq, h1, h2, choose_two_succ_nat, pow_succ, pow_add]
  have hne1 : φ ≠ 0 := hφ.ne'
  have hne2 : q ≠ 0 := hq.ne'
  field_simp

/-- The diagonally conjugated matrix $D_n A_n D_n^{-1}$ is symmetric for $\varphi > 0$. -/
theorem isSymm_symmDiagMatrix_mul_weightedAdjReal_mul_inv {n : ℕ} {φ : ℝ} (hφ : 0 < φ) :
    Matrix.IsSymm (symmDiagMatrix F n φ * weightedAdjReal F n φ * symmDiagInvMatrix F n φ) := by
  classical
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  ext X Y
  simp only [Matrix.transpose_apply, symmDiagInvMatrix, symmDiagMatrix, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  set k := Module.finrank F X
  set r := Module.finrank F Y
  by_cases hYX : Y ≤ X ∧ k = r + 1
  · obtain ⟨hsub, hkr⟩ := hYX
    have h1 : weightedAdjReal F n φ X Y = 1 := weightedAdjReal_of_cov_left F φ hsub hkr
    have h2 : weightedAdjReal F n φ Y X = φ * (Fintype.card F : ℝ) ^ r :=
      weightedAdjReal_of_cov_right F φ hsub hkr
    rw [h1, h2, hkr, mul_one, symm_entry_aux hq hφ r, symm_entry_aux' hq hφ r]
  · by_cases hXY : X ≤ Y ∧ r = k + 1
    · obtain ⟨hsub, hrk⟩ := hXY
      have h1 : weightedAdjReal F n φ X Y = φ * (Fintype.card F : ℝ) ^ k :=
        weightedAdjReal_of_cov_right F φ hsub hrk
      have h2 : weightedAdjReal F n φ Y X = 1 := weightedAdjReal_of_cov_left F φ hsub hrk
      rw [h1, h2, hrk, mul_one, symm_entry_aux hq hφ k, symm_entry_aux' hq hφ k]
    · by_cases heq : X = Y
      · subst heq; ring
      · rw [weightedAdjReal_of_unrelated F φ hYX hXY heq,
          weightedAdjReal_of_unrelated F φ hXY hYX (Ne.symm heq)]
        simp

/-- The real dual adjacency matrix $A_n^*$, diagonal with entries $q^{-\dim(X)}$. -/
noncomputable def dualAdjReal (n : ℕ) :
    Matrix (Submodule F (Fin n → F)) (Submodule F (Fin n → F)) ℝ :=
  Matrix.diagonal fun X ↦ ((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F X

/-- The complex dual adjacency matrix $A_n^*$ over $\mathbb{C}$. -/
noncomputable def dualAdjMatrix (n : ℕ) :
    Matrix (Submodule F (Fin n → F)) (Submodule F (Fin n → F)) ℂ :=
  (dualAdjReal F n).map Complex.ofReal

@[simp, grind =] lemma dualAdjMatrix_apply (n : ℕ) (X Y : Submodule F (Fin n → F)) :
    dualAdjMatrix F n X Y = (dualAdjReal F n X Y : ℂ) := rfl

end GeometryAndMatrices

section StdVecBasic

variable (F : Type*) [Field F]

/-- The standard basis vector in $\mathbb{C}[B_q(n)]$ indexed by $X \in B_q(n)$. -/
noncomputable def stdVec {n : ℕ} (X : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) → ℂ := by
  classical
  exact Pi.single X 1

@[simp, grind =] lemma stdVec_apply_self {n : ℕ} (X : Submodule F (Fin n → F)) :
    stdVec F X X = 1 := by
  classical
  simp [stdVec]

@[simp, grind =] lemma stdVec_apply_of_ne {n : ℕ} {X Y : Submodule F (Fin n → F)} (h : Y ≠ X) :
    stdVec F X Y = 0 := by
  classical
  simp [stdVec, Pi.single_eq_of_ne h]

/-- The projection operator $I_{n, k} : \mathbb{C}[B_q(n)] \to \mathbb{C}[B_q(n)]$ onto
$\mathbb{C}[B_q(n, k)]$. -/
noncomputable def projOp (n k : ℕ) :
    (Submodule F (Fin n → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin n → F) → ℂ) where
  toFun v Y := if Module.finrank F Y = k then v Y else 0
  map_add' u v := by ext Y; dsimp; split_ifs <;> simp
  map_smul' c v := by ext Y; dsimp; split_ifs <;> simp

lemma projOp_apply (n k : ℕ) (v : Submodule F (Fin n → F) → ℂ) (Y : Submodule F (Fin n → F)) :
    projOp F n k v Y = if Module.finrank F Y = k then v Y else 0 := rfl

@[simp, grind =] lemma projOp_stdVec (n k : ℕ) (X : Submodule F (Fin n → F)) :
    projOp F n k (stdVec F X) = if Module.finrank F X = k then stdVec F X else 0 := by
  ext Y
  dsimp [projOp]
  by_cases hYX : Y = X
  · subst hYX; split_ifs <;> simp
  · rw [stdVec_apply_of_ne F hYX]; split_ifs <;> simp [stdVec_apply_of_ne F hYX]

end StdVecBasic

section OperatorsAndInnerProduct

variable (F : Type*) [Field F] [Fintype F]

/-- Classical filter on the finite lattice of subspaces of $\mathbb{F}_q^n$. -/
noncomputable def geomFilter (n : ℕ) (P : Submodule F (Fin n → F) → Prop) :
    Finset (Submodule F (Fin n → F)) :=
  @Finset.filter (Submodule F (Fin n → F)) P (Classical.decPred P) Finset.univ

lemma mem_geomFilter {n : ℕ} {P : Submodule F (Fin n → F) → Prop} {Z : Submodule F (Fin n → F)} :
    Z ∈ geomFilter F n P ↔ P Z := by
  simp only [geomFilter, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The $k$-th down operator $D_{n, k} : \mathbb{C}[B_q(n)] \to \mathbb{C}[B_q(n)]$. -/
noncomputable def downLevelOp (n k : ℕ) :
    (Submodule F (Fin n → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin n → F) → ℂ) where
  toFun v Y :=
    if Module.finrank F Y + 1 = k then
      ∑ X ∈ geomFilter F n (fun X ↦ Y ≤ X ∧ Module.finrank F X = k), v X
    else 0
  map_add' u v := by
    ext Y; dsimp; split_ifs
    · exact Finset.sum_add_distrib
    · simp
  map_smul' c v := by
    ext Y; dsimp; split_ifs
    · simp [Finset.mul_sum]
    · simp

lemma downLevelOp_apply (n k : ℕ) (v : Submodule F (Fin n → F) → ℂ)
    (Y : Submodule F (Fin n → F)) :
    downLevelOp F n k v Y =
      if Module.finrank F Y + 1 = k then
        ∑ X ∈ geomFilter F n (fun X ↦ Y ≤ X ∧ Module.finrank F X = k), v X
      else 0 := rfl

@[simp, grind =] lemma downLevelOp_zero (n : ℕ) : downLevelOp F n 0 = 0 := by
  ext v Y; simp [downLevelOp]

lemma vec_eq_sum_stdVec {n : ℕ} (v : Submodule F (Fin n → F) → ℂ) :
    v = ∑ X : Submodule F (Fin n → F), v X • stdVec F X := by
  classical
  ext Y
  simp [stdVec, Pi.single_apply]

/-- The $k$-th up operator $U_{n, k} : \mathbb{C}[B_q(n)] \to \mathbb{C}[B_q(n)]$. -/
noncomputable def upLevelOp (n k : ℕ) :
    (Submodule F (Fin n → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin n → F) → ℂ) where
  toFun v Y :=
    if Module.finrank F Y = k + 1 then
      ∑ X ∈ geomFilter F n (fun X ↦ X ≤ Y ∧ Module.finrank F X = k), v X
    else 0
  map_add' u v := by
    ext Y; dsimp; split_ifs
    · exact Finset.sum_add_distrib
    · simp
  map_smul' c v := by
    ext Y; dsimp; split_ifs
    · simp [Finset.mul_sum]
    · simp

lemma upLevelOp_stdVec (n k : ℕ) (X : Submodule F (Fin n → F)) :
    upLevelOp F n k (stdVec F X) =
      if Module.finrank F X = k then
        ∑ Y ∈ geomFilter F n (fun Y ↦ X ≤ Y ∧ Module.finrank F Y = k + 1), stdVec F Y
      else 0 := by
  ext Z
  dsimp [upLevelOp, stdVec]
  by_cases hXk : Module.finrank F X = k
  · simp only [hXk, ↓reduceIte, Finset.sum_apply]
    by_cases hZk : Module.finrank F Z = k + 1
    · simp only [hZk, ↓reduceIte]
      by_cases hXZ : X ≤ Z
      · symm
        rw [Finset.sum_eq_single Z]
        · simp [Pi.single_apply, mem_geomFilter, hXk, hXZ]
        · intro Y _ hYZ
          exact stdVec_apply_of_ne F (Ne.symm hYZ)
        · intro hmem
          rw [mem_geomFilter] at hmem
          exact absurd ⟨hXZ, hZk⟩ hmem
      · simp [mem_geomFilter, hXZ]
    · simp only [hZk, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun Y hY ↦ ?_
      rw [mem_geomFilter] at hY
      have hZY : Z ≠ Y := fun h ↦ hZk (h ▸ hY.2)
      exact stdVec_apply_of_ne F hZY
  · simp only [hXk, ↓reduceIte, Pi.zero_apply]
    split_ifs with hZk
    · refine Finset.sum_eq_zero fun W hW ↦ ?_
      rw [mem_geomFilter] at hW
      have hWX : W ≠ X := fun h ↦ hXk (h ▸ hW.2)
      exact stdVec_apply_of_ne F hWX
    · rfl

/-- The up operator $U_n = \sum_{k=0}^n U_{n, k}$ on $\mathbb{C}[B_q(n)]$. -/
noncomputable def upOp (n : ℕ) :
    (Submodule F (Fin n → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin n → F) → ℂ) :=
  ∑ k ∈ Finset.range (n + 1), upLevelOp F n k

lemma upOp_stdVec (n : ℕ) (X : Submodule F (Fin n → F)) :
    upOp F n (stdVec F X) =
      ∑ Y ∈ geomFilter F n (fun Y ↦ X ≤ Y ∧ Module.finrank F Y = Module.finrank F X + 1),
        stdVec F Y := by
  have hle : Module.finrank F X ≤ n := by
    simpa using Submodule.finrank_le X
  rw [upOp, LinearMap.sum_apply]
  simp_rw [upLevelOp_stdVec]
  rw [Finset.sum_eq_single (Module.finrank F X)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem

lemma downLevelOp_stdVec (n k : ℕ) (X : Submodule F (Fin n → F)) :
    downLevelOp F n k (stdVec F X) =
      if Module.finrank F X = k then
        ∑ Y ∈ geomFilter F n (fun Y ↦ Y ≤ X ∧ Module.finrank F Y + 1 = k), stdVec F Y
      else 0 := by
  ext Z
  dsimp [downLevelOp, stdVec]
  by_cases hXk : Module.finrank F X = k
  · simp only [hXk, ↓reduceIte, Finset.sum_apply]
    by_cases hZk : Module.finrank F Z + 1 = k
    · simp only [hZk, ↓reduceIte]
      by_cases hZX : Z ≤ X
      · symm
        rw [Finset.sum_eq_single Z]
        · simp [Pi.single_apply, mem_geomFilter, hXk, hZX]
        · intro Y _ hYZ
          exact stdVec_apply_of_ne F (Ne.symm hYZ)
        · intro hmem
          rw [mem_geomFilter] at hmem
          exact absurd ⟨hZX, hZk⟩ hmem
      · simp [mem_geomFilter, hZX]
    · simp only [hZk, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun Y hY ↦ ?_
      rw [mem_geomFilter] at hY
      have hZY : Z ≠ Y := fun h ↦ hZk (h ▸ hY.2)
      exact stdVec_apply_of_ne F hZY
  · simp only [hXk, ↓reduceIte, Pi.zero_apply]
    split_ifs with hZk
    · refine Finset.sum_eq_zero fun W hW ↦ ?_
      rw [mem_geomFilter] at hW
      have hWX : W ≠ X := fun h ↦ hXk (h ▸ hW.2)
      exact stdVec_apply_of_ne F hWX
    · rfl

/-- The down operator $D_n = \sum_{k=0}^n D_{n, k}$ on $\mathbb{C}[B_q(n)]$. -/
noncomputable def downOp (n : ℕ) :
    (Submodule F (Fin n → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin n → F) → ℂ) :=
  ∑ k ∈ Finset.range (n + 1), downLevelOp F n k

lemma downOp_def (n : ℕ) :
    downOp F n = ∑ k ∈ Finset.range (n + 1), downLevelOp F n k := rfl

lemma downOp_stdVec (n : ℕ) (X : Submodule F (Fin n → F)) :
    downOp F n (stdVec F X) =
      ∑ Y ∈ geomFilter F n (fun Y ↦ Y ≤ X ∧ Module.finrank F X = Module.finrank F Y + 1),
        stdVec F Y := by
  have hle : Module.finrank F X ≤ n := by
    simpa using Submodule.finrank_le X
  rw [downOp, LinearMap.sum_apply]
  simp_rw [downLevelOp_stdVec]
  rw [Finset.sum_eq_single (Module.finrank F X)]
  · simp only [↓reduceIte]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext Y; simp only [mem_geomFilter, eq_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem

/-- The linear operator $\mathcal{A}_n : \mathbb{C}[B_q(n)] \to \mathbb{C}[B_q(n)]$ represented by
$A_n$ in the standard basis. -/
noncomputable def adjOp (n : ℕ) (φ : ℝ) :
    (Submodule F (Fin n → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin n → F) → ℂ) :=
  Matrix.mulVecLin (weightedAdjMatrix F n φ)

lemma adjOp_def (n : ℕ) (φ : ℝ) :
    adjOp F n φ = Matrix.mulVecLin (weightedAdjMatrix F n φ) := rfl

/-- The linear operator $\mathcal{A}_n^* : \mathbb{C}[B_q(n)] \to \mathbb{C}[B_q(n)]$ represented
by $A_n^*$ in the standard basis. -/
noncomputable def dualAdjOp (n : ℕ) :
    (Submodule F (Fin n → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin n → F) → ℂ) :=
  Matrix.mulVecLin (dualAdjMatrix F n)

lemma adjOp_stdVec (n : ℕ) (φ : ℝ) (Y : Submodule F (Fin n → F)) :
    adjOp F n φ (stdVec F Y) =
      ∑ X : Submodule F (Fin n → F), weightedAdjMatrix F n φ X Y • stdVec F X := by
  classical
  ext Z
  simp [adjOp, stdVec, Pi.single_apply, Matrix.mulVec, dotProduct]

@[simp, grind =] lemma dualAdjOp_stdVec (n : ℕ) (X : Submodule F (Fin n → F)) :
    dualAdjOp F n (stdVec F X) =
      ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F X : ℝ) : ℂ) • stdVec F X := by
  classical
  ext Z
  simp only [dualAdjOp, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, dualAdjMatrix_apply,
    dualAdjReal, Matrix.diagonal_apply, stdVec, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hZX
  · subst hZX; simp
  · simp [hZX]

/-- Operator decomposition of $\mathcal{A}_n$ into $U_n$, $D_{n, k}$, and $I_{n, k}$. -/
theorem adjOp_eq_sum_operators (n : ℕ) (φ : ℝ) :
    adjOp F n φ =
      upOp F n +
        ∑ k ∈ Finset.range n,
          ((φ * (Fintype.card F : ℝ) ^ k : ℝ) : ℂ) • downLevelOp F n (k + 1) +
        ∑ k ∈ Finset.range (n + 1),
          (((φ - 1) / ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ k : ℝ) : ℂ) •
            projOp F n k := by
  refine LinearMap.ext fun v ↦ funext fun Z ↦ ?_
  rw [vec_eq_sum_stdVec F v, map_sum, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  congr 1
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [adjOp_stdVec, upOp_stdVec]
  have hle : Module.finrank F Y ≤ n := by simpa using Submodule.finrank_le Y
  have hdown :
      (∑ k ∈ Finset.range n,
        ((φ * (Fintype.card F : ℝ) ^ k : ℝ) : ℂ) * downLevelOp F n (k + 1) (stdVec F Y) Z) =
      if 0 < Module.finrank F Y then
        ((φ * (Fintype.card F : ℝ) ^ (Module.finrank F Y - 1) : ℝ) : ℂ) *
          (∑ X ∈ geomFilter F n (fun X ↦ X ≤ Y ∧ Module.finrank F X + 1 = Module.finrank F Y),
            stdVec F X) Z
      else 0 := by
    cases hr : Module.finrank F Y with
    | zero =>
      simp only [lt_self_iff_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [downLevelOp_stdVec]
      simp [hr]
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.succ_pos, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · rw [downLevelOp_stdVec]; simp [hr]
      · intro k _ hkm
        rw [downLevelOp_stdVec]
        simp [hr, Ne.symm hkm]
      · intro hmem
        exfalso; apply hmem; rw [Finset.mem_range]; omega
  have hproj :
      (∑ k ∈ Finset.range (n + 1),
        (((φ - 1) / ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ k : ℝ) : ℂ) *
          projOp F n k (stdVec F Y) Z) =
      (((φ - 1) / ((Fintype.card F : ℝ) - 1) *
        (Fintype.card F : ℝ) ^ Module.finrank F Y : ℝ) : ℂ) * stdVec F Y Z := by
    rw [Finset.sum_eq_single (Module.finrank F Y)]
    · rw [projOp_stdVec]; simp
    · intro k _ hkm
      rw [projOp_stdVec]; simp [Ne.symm hkm]
    · intro hmem
      exfalso; apply hmem; rw [Finset.mem_range]; omega
  rw [hdown, hproj]
  have hlhs :
      (∑ X : Submodule F (Fin n → F),
        weightedAdjMatrix F n φ X Y • stdVec F X) Z =
      (weightedAdjReal F n φ Z Y : ℂ) := by
    rw [Finset.sum_apply, Finset.sum_eq_single Z]
    · simp [weightedAdjMatrix_apply, stdVec_apply_self]
    · intro X _ hXZ
      simp [stdVec_apply_of_ne F (Ne.symm hXZ)]
    · intro hmem; exact absurd (Finset.mem_univ Z) hmem
  rw [hlhs, Finset.sum_apply]
  by_cases hYZ : Y ≤ Z ∧ Module.finrank F Z = Module.finrank F Y + 1
  · have h1 : weightedAdjReal F n φ Z Y = 1 := weightedAdjReal_of_cov_left F φ hYZ.1 hYZ.2
    have hneq : Z ≠ Y := fun h ↦ by subst h; omega
    rw [h1, Complex.ofReal_one, stdVec_apply_of_ne F hneq]
    symm
    rw [Finset.sum_eq_single Z]
    · rw [stdVec_apply_self]
      split_ifs with hpos
      · rw [Finset.sum_apply, Finset.sum_eq_zero]
        · simp
        · intro x hx
          rw [mem_geomFilter] at hx
          exact stdVec_apply_of_ne F fun h ↦ by subst h; omega
      · simp
    · intro x _ hxZ; exact stdVec_apply_of_ne F (Ne.symm hxZ)
    · intro hmem
      rw [mem_geomFilter] at hmem
      exact absurd hYZ hmem
  · by_cases hZY : Z ≤ Y ∧ Module.finrank F Y = Module.finrank F Z + 1
    · have h1 : weightedAdjReal F n φ Z Y = φ * (Fintype.card F : ℝ) ^ Module.finrank F Z :=
        weightedAdjReal_of_cov_right F φ hZY.1 hZY.2
      have hpos : 0 < Module.finrank F Y := by omega
      have hm : Module.finrank F Y - 1 = Module.finrank F Z := by omega
      have hneq : Z ≠ Y := fun h ↦ by subst h; omega
      rw [h1, stdVec_apply_of_ne F hneq, hm]
      symm
      rw [Finset.sum_eq_zero]
      · simp only [hpos, ↓reduceIte, zero_add, mul_zero, add_zero, Finset.sum_apply]
        rw [Finset.sum_eq_single Z]
        · rw [stdVec_apply_self, mul_one]
        · intro x _ hxZ; exact stdVec_apply_of_ne F (Ne.symm hxZ)
        · intro hmem
          rw [mem_geomFilter] at hmem
          exact absurd ⟨hZY.1, hZY.2.symm⟩ hmem
      · intro x hx
        rw [mem_geomFilter] at hx
        exact stdVec_apply_of_ne F fun h ↦ by subst h; omega
    · by_cases heq : Z = Y
      · subst heq
        rw [weightedAdjReal_self, stdVec_apply_self]
        symm
        rw [Finset.sum_eq_zero]
        · split_ifs with hpos
          · rw [Finset.sum_apply, Finset.sum_eq_zero]
            · simp
            · intro x hx
              rw [mem_geomFilter] at hx
              exact stdVec_apply_of_ne F fun h ↦ by subst h; omega
          · simp
        · intro x hx
          rw [mem_geomFilter] at hx
          exact stdVec_apply_of_ne F fun h ↦ by subst h; omega
      · rw [weightedAdjReal_of_unrelated F φ hYZ hZY heq, Complex.ofReal_zero,
          stdVec_apply_of_ne F heq]
        symm
        rw [Finset.sum_eq_zero]
        · split_ifs with hpos
          · rw [Finset.sum_apply, Finset.sum_eq_zero]
            · simp
            · intro x hx
              rw [mem_geomFilter] at hx
              exact stdVec_apply_of_ne F fun h ↦ by subst h; exact hZY ⟨hx.1, hx.2.symm⟩
          · simp
        · intro x hx
          rw [mem_geomFilter] at hx
          exact stdVec_apply_of_ne F fun h ↦ by subst h; exact hYZ ⟨hx.1, hx.2⟩

/-- Kemp's normalizing product $P_q(n) = \prod_{k=0}^{n-1} (1 + \varphi q^k)$. -/
noncomputable def kempNorm (n : ℕ) (φ : ℝ) : ℝ :=
  ∏ k ∈ Finset.range n, (1 + φ * (Fintype.card F : ℝ) ^ k)

omit [Field F] in
lemma kempNorm_zero (φ : ℝ) : kempNorm F 0 φ = 1 := by simp [kempNorm]

omit [Field F] in
lemma kempNorm_succ (n : ℕ) (φ : ℝ) :
    kempNorm F (n + 1) φ = kempNorm F n φ * (1 + φ * (Fintype.card F : ℝ) ^ n) :=
  Finset.prod_range_succ _ n

lemma kempNorm_pos {n : ℕ} {φ : ℝ} (hφ : 0 < φ) : 0 < kempNorm F n φ := by
  refine Finset.prod_pos fun k _ ↦ ?_
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  linarith [mul_pos hφ (pow_pos hq k)]

/-- Kemp's probability weight $\pi(X) = \frac{\varphi^{\dim X} q^{\binom{\dim X}{2}}}{P_q(n)}$
on $B_q(n)$. -/
noncomputable def kempWeight (n : ℕ) (φ : ℝ) (X : Submodule F (Fin n → F)) : ℝ :=
  φ ^ Module.finrank F X * (Fintype.card F : ℝ) ^ (Module.finrank F X).choose 2 / kempNorm F n φ

lemma kempWeight_def (n : ℕ) (φ : ℝ) (X : Submodule F (Fin n → F)) :
    kempWeight F n φ X =
      φ ^ Module.finrank F X * (Fintype.card F : ℝ) ^ (Module.finrank F X).choose 2 /
        kempNorm F n φ := rfl

lemma kempWeight_pos {n : ℕ} {φ : ℝ} (hφ : 0 < φ) (X : Submodule F (Fin n → F)) :
    0 < kempWeight F n φ X := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  exact div_pos (mul_pos (pow_pos hφ _) (pow_pos hq _)) (kempNorm_pos F hφ)

/-- Kemp's weighted Hermitian inner product $\langle u, v \rangle_\pi$ on $\mathbb{C}[B_q(n)]$. -/
noncomputable def kempInner (n : ℕ) (φ : ℝ) (u v : Submodule F (Fin n → F) → ℂ) : ℂ :=
  ∑ X : Submodule F (Fin n → F), star (u X) * v X * (kempWeight F n φ X : ℂ)

lemma kempInner_def (n : ℕ) (φ : ℝ) (u v : Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ u v =
      ∑ X : Submodule F (Fin n → F), star (u X) * v X * (kempWeight F n φ X : ℂ) := rfl

lemma kempInner_add_left (n : ℕ) (φ : ℝ) (u₁ u₂ v : Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ (u₁ + u₂) v = kempInner F n φ u₁ v + kempInner F n φ u₂ v := by
  simp only [kempInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

lemma kempInner_add_right (n : ℕ) (φ : ℝ) (u v₁ v₂ : Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ u (v₁ + v₂) = kempInner F n φ u v₁ + kempInner F n φ u v₂ := by
  simp only [kempInner, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma kempInner_smul_left (n : ℕ) (φ : ℝ) (c : ℂ) (u v : Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ (c • u) v = star c * kempInner F n φ u v := by
  simp only [kempInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ by ring

lemma kempInner_smul_right (n : ℕ) (φ : ℝ) (c : ℂ) (u v : Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ u (c • v) = c * kempInner F n φ u v := by
  simp only [kempInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ by ring

lemma kempInner_conj_symm (n : ℕ) (φ : ℝ) (u v : Submodule F (Fin n → F) → ℂ) :
    star (kempInner F n φ v u) = kempInner F n φ u v := by
  simp only [kempInner, star_sum, star_mul', Complex.star_def, starRingEnd_self_apply,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun X _ ↦ by ring

lemma kempInner_self_re_pos {n : ℕ} {φ : ℝ} (hφ : 0 < φ)
    {u : Submodule F (Fin n → F) → ℂ} (hu : u ≠ 0) :
    0 < (kempInner F n φ u u).re := by
  obtain ⟨X₀, hX₀⟩ := Function.ne_iff.mp hu
  simp only [kempInner, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  refine Finset.sum_pos' (fun X _ ↦ ?_) ⟨X₀, Finset.mem_univ X₀, ?_⟩
  · have hre : 0 ≤ (star (u X)).re * (u X).re - (star (u X)).im * (u X).im := by
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      nlinarith [sq_nonneg (u X).re, sq_nonneg (u X).im]
    exact mul_nonneg hre (kempWeight_pos F hφ X).le
  · have hre : 0 < (star (u X₀)).re * (u X₀).re - (star (u X₀)).im * (u X₀).im := by
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      by_contra hle
      have hre0 : (u X₀).re = 0 := by nlinarith [sq_nonneg (u X₀).re, sq_nonneg (u X₀).im]
      have him0 : (u X₀).im = 0 := by nlinarith [sq_nonneg (u X₀).re, sq_nonneg (u X₀).im]
      exact hX₀ (Complex.ext hre0 him0)
    exact mul_pos hre (kempWeight_pos F hφ X₀)

lemma kempInner_self_ne_zero {n : ℕ} {φ : ℝ} (hφ : 0 < φ)
    {u : Submodule F (Fin n → F) → ℂ} (hu : u ≠ 0) :
    kempInner F n φ u u ≠ 0 :=
  fun h ↦ (kempInner_self_re_pos F hφ hu).ne' (by rw [h, Complex.zero_re])

lemma kempInner_stdVec_of_ne (n : ℕ) (φ : ℝ) {X Y : Submodule F (Fin n → F)} (hXY : X ≠ Y) :
    kempInner F n φ (stdVec F X) (stdVec F Y) = 0 := by
  refine Finset.sum_eq_zero fun Z _ ↦ ?_
  by_cases hZX : Z = X
  · subst hZX
    rw [stdVec_apply_of_ne F hXY, mul_zero, zero_mul]
  · rw [stdVec_apply_of_ne F hZX, star_zero, zero_mul, zero_mul]

@[simp, grind =] lemma kempInner_stdVec_self (n : ℕ) (φ : ℝ) (X : Submodule F (Fin n → F)) :
    kempInner F n φ (stdVec F X) (stdVec F X) = (kempWeight F n φ X : ℂ) := by
  rw [kempInner, Finset.sum_eq_single X]
  · simp
  · intro Z _ hZX; simp [stdVec_apply_of_ne F hZX]
  · intro hmem; exact absurd (Finset.mem_univ X) hmem

private lemma weightedAdjReal_kempWeight_symm {n : ℕ} {φ : ℝ} (hφ : 0 < φ)
    (X Y : Submodule F (Fin n → F)) :
    weightedAdjReal F n φ Y X * kempWeight F n φ Y =
      weightedAdjReal F n φ X Y * kempWeight F n φ X := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hP : kempNorm F n φ ≠ 0 := (kempNorm_pos F hφ).ne'
  by_cases hYX : Y ≤ X ∧ Module.finrank F X = Module.finrank F Y + 1
  · obtain ⟨hsub, hkr⟩ := hYX
    rw [weightedAdjReal_of_cov_right F φ hsub hkr, weightedAdjReal_of_cov_left F φ hsub hkr,
      one_mul, kempWeight, kempWeight, hkr, choose_two_succ_nat, pow_succ, pow_add]
    field_simp
  · by_cases hXY : X ≤ Y ∧ Module.finrank F Y = Module.finrank F X + 1
    · obtain ⟨hsub, hrk⟩ := hXY
      rw [weightedAdjReal_of_cov_left F φ hsub hrk, weightedAdjReal_of_cov_right F φ hsub hrk,
        one_mul, kempWeight, kempWeight, hrk, choose_two_succ_nat, pow_succ, pow_add]
      field_simp
    · by_cases heq : X = Y
      · subst heq; rfl
      · rw [weightedAdjReal_of_unrelated F φ hXY hYX (Ne.symm heq),
          weightedAdjReal_of_unrelated F φ hYX hXY heq]
        simp

/-- Self-adjointness of $\mathcal{A}_n$ with respect to $\langle \cdot, \cdot \rangle_\pi$. -/
theorem kempInner_adjOp_left {n : ℕ} {φ : ℝ} (hφ : 0 < φ)
    (u v : Submodule F (Fin n → F) → ℂ) :
    kempInner F n φ (adjOp F n φ u) v = kempInner F n φ u (adjOp F n φ v) := by
  simp only [kempInner, adjOp, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    weightedAdjMatrix_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
  have hsym : (weightedAdjReal F n φ Y X : ℂ) * (kempWeight F n φ Y : ℂ) =
      (weightedAdjReal F n φ X Y : ℂ) * (kempWeight F n φ X : ℂ) := by
    exact_mod_cast weightedAdjReal_kempWeight_symm F hφ X Y
  calc
    (weightedAdjReal F n φ Y X : ℂ) * star (u X) * v Y * (kempWeight F n φ Y : ℂ)
      = star (u X) * v Y * ((weightedAdjReal F n φ Y X : ℂ) * (kempWeight F n φ Y : ℂ)) := by ring
    _ = star (u X) * v Y * ((weightedAdjReal F n φ X Y : ℂ) * (kempWeight F n φ X : ℂ)) := by
        rw [hsym]
    _ = star (u X) * ((weightedAdjReal F n φ X Y : ℂ) * v Y) * (kempWeight F n φ X : ℂ) := by ring

end OperatorsAndInnerProduct

section Eigenvalues

/-- The $k$-th eigenvalue $\frac{\varphi q^{n - k} - q^k}{q - 1}$ of $A_n$. -/
noncomputable def eigenval (F : Type*) [Fintype F] (n : ℕ) (φ : ℝ) (k : ℕ) : ℝ :=
  (φ * (Fintype.card F : ℝ) ^ (n - k) - (Fintype.card F : ℝ) ^ k) /
    ((Fintype.card F : ℝ) - 1)

lemma eigenval_def (F : Type*) [Fintype F] (n : ℕ) (φ : ℝ) (k : ℕ) :
    eigenval F n φ k =
      (φ * (Fintype.card F : ℝ) ^ (n - k) - (Fintype.card F : ℝ) ^ k) /
        ((Fintype.card F : ℝ) - 1) := rfl

/-- For $\varphi > 0$, the eigenvalues $k \mapsto \frac{\varphi q^{n-k} - q^k}{q - 1}$ are strictly
decreasing on $\{0, \dots, n\}$, hence pairwise distinct. -/
theorem strictAntiOn_eigenval (F : Type*) [Field F] [Fintype F] {n : ℕ} {φ : ℝ} (hφ : 0 < φ) :
    StrictAntiOn (eigenval F n φ) (Set.Iic n) := by
  intro a ha b hb hab
  have hba : a ≤ n := ha
  have hbb : b ≤ n := hb
  have hq1 : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq_sub : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq1
  rw [eigenval_def, eigenval_def, div_lt_div_iff_of_pos_right hq_sub]
  have h1 : (Fintype.card F : ℝ) ^ (n - b) < (Fintype.card F : ℝ) ^ (n - a) :=
    pow_lt_pow_right₀ hq1 (by omega)
  have h2 : (Fintype.card F : ℝ) ^ a < (Fintype.card F : ℝ) ^ b :=
    pow_lt_pow_right₀ hq1 hab
  nlinarith

lemma eigenval_injective (F : Type*) [Field F] [Fintype F] {n : ℕ} {φ : ℝ} (hφ : 0 < φ)
    {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (heq : eigenval F n φ a = eigenval F n φ b) : a = b :=
  (strictAntiOn_eigenval F hφ).injOn ha hb heq

/-- The eigenspace $E_n(k) \subseteq \mathbb{C}[B_q(n)]$ for $k \in \mathbb{Z}$, set to $\bot$
outside $0 \le k \le n$. -/
noncomputable def eigenspaceA (F : Type*) [Field F] [Fintype F] (n : ℕ) (φ : ℝ) (k : ℤ) :
    Submodule ℂ (Submodule F (Fin n → F) → ℂ) :=
  if 0 ≤ k ∧ k ≤ n then
    Module.End.eigenspace (adjOp F n φ) (eigenval F n φ k.toNat : ℂ)
  else ⊥

lemma eigenspaceA_def (F : Type*) [Field F] [Fintype F] (n : ℕ) (φ : ℝ) (k : ℤ) :
    eigenspaceA F n φ k =
      if 0 ≤ k ∧ k ≤ n then
        Module.End.eigenspace (adjOp F n φ) (eigenval F n φ k.toNat : ℂ)
      else ⊥ := rfl

lemma eigenspaceA_of_neg (F : Type*) [Field F] [Fintype F] {n : ℕ} (φ : ℝ) {k : ℤ} (hk : k < 0) :
    eigenspaceA F n φ k = ⊥ := by
  simp only [eigenspaceA]
  split_ifs with h
  · omega
  · rfl

lemma eigenspaceA_of_gt (F : Type*) [Field F] [Fintype F] {n : ℕ} (φ : ℝ) {k : ℤ}
    (hk : (n : ℤ) < k) :
    eigenspaceA F n φ k = ⊥ := by
  simp only [eigenspaceA]
  split_ifs with h
  · omega
  · rfl

lemma eigenspaceA_natCast (F : Type*) [Field F] [Fintype F] (n : ℕ) (φ : ℝ) {k : ℕ} (hk : k ≤ n) :
    eigenspaceA F n φ (k : ℤ) =
      Module.End.eigenspace (adjOp F n φ) (eigenval F n φ k : ℂ) := by
  simp only [eigenspaceA, Int.toNat_natCast]
  split_ifs with h
  · rfl
  · omega

end Eigenvalues

section Indexing

/-- The set $\mathcal{N}_q(n)$ of nontrivial degree-1 characters of $\mathbb{F}_q^n$. -/
abbrev NontrivialChar (F : Type*) [Field F] (n : ℕ) : Type _ :=
  {χ : AddChar (Fin n → F) ℂ // χ ≠ 1}

/-- The inductively defined indexing set $\mathcal{E}_q(n)$ for the eigenbasis of $A_n$. -/
inductive EigenIndex (F : Type*) [Field F] : ℕ → Type _
  | nil : EigenIndex F 0
  | zero {n : ℕ} (β : EigenIndex F n) : EigenIndex F (n + 1)
  | one {n : ℕ} (β : EigenIndex F n) : EigenIndex F (n + 1)
  | char {n : ℕ} (β : EigenIndex F n) (χ : NontrivialChar F (n + 1)) : EigenIndex F (n + 2)

/-- The number $N(\alpha)$ of nonzero entries in $\alpha \in \mathcal{E}_q(n)$. -/
def nonzeroCount {F : Type*} [Field F] : ∀ {n : ℕ}, EigenIndex F n → ℕ
  | _, .nil => 0
  | _, .zero β => nonzeroCount β
  | _, .one β => nonzeroCount β + 1
  | _, .char β _ => nonzeroCount β + 1

@[simp, grind =] lemma nonzeroCount_nil {F : Type*} [Field F] :
    nonzeroCount (F := F) .nil = 0 := rfl

@[simp, grind =] lemma nonzeroCount_zero {F : Type*} [Field F] {n : ℕ} (β : EigenIndex F n) :
    nonzeroCount (.zero β) = nonzeroCount β := rfl

@[simp, grind =] lemma nonzeroCount_one {F : Type*} [Field F] {n : ℕ} (β : EigenIndex F n) :
    nonzeroCount (.one β) = nonzeroCount β + 1 := rfl

@[simp, grind =] lemma nonzeroCount_char {F : Type*} [Field F] {n : ℕ} (β : EigenIndex F n)
    (χ : NontrivialChar F (n + 1)) :
    nonzeroCount (.char β χ) = nonzeroCount β + 1 := rfl

lemma nonzeroCount_le {F : Type*} [Field F] {n : ℕ} (α : EigenIndex F n) :
    nonzeroCount α ≤ n := by
  induction α with
  | nil => exact le_rfl
  | zero β ih => exact Nat.le_succ_of_le ih
  | one β ih => exact Nat.succ_le_succ ih
  | char β _ ih => exact Nat.succ_le_succ (Nat.le_succ_of_le ih)

/-- The graded slice $\mathcal{E}_q(n, k) = \{\alpha \in \mathcal{E}_q(n) \mid N(\alpha) = k\}$. -/
abbrev EigenIndexLevel (F : Type*) [Field F] (n k : ℕ) : Type _ :=
  {α : EigenIndex F n // nonzeroCount α = k}

end Indexing

end Papers.arxiv_2407_17796
