module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monse Guedes-Ayala, Pierre-Louis Poirion,
   Lars Schewe, Akiko Takeda, "Sparse Sub-gaussian Random Projections for Semidefinite
   Programming Relaxations", arXiv:2406.14249v1, https://arxiv.org/abs/2406.14249v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Matrix.PosDef

/-!
# Core Definitions for Sparse Sub-Gaussian Random Projections of SDPs

Foundational definitions and structural APIs for congruence-based random projections of
semidefinite programs, formalized in Lean with standard axioms:

1. **Frobenius pairing, congruence projection, and lifting maps**: `frobeniusInner`,
   `congruenceMap` ($\phi_P(A) = P A P^\top$), and `liftMap` ($Y \mapsto P^\top Y P$), with
   symmetry, positive semidefiniteness, full-row-rank positive definiteness, and adjointness
   identities.
2. **Original and projected semidefinite programs**: `SdpData`, `SdpData.project`, primal and
   dual objectives, feasible sets, optimal values in `EReal`, optimality predicates, and
   $\varepsilon$-feasibility.
3. **Dual-bounded regularized and auxiliary programs**: `DualBounds`, `RegPrimalVar`,
   `regPrimalObj`, `IsRegPrimalFeasible`, `IsRegPrimalSlater`, `IsRegDualFeasible`,
   `regPrimalOptVal`, `regDualOptVal`, `auxRhs`, and `SdpData.auxProjected`.
4. **Sparse sub-Gaussian random projection ensemble**: `IsSparseSubgaussianProjector` (entrywise
   independent $B_{ij} G_{ij}$ with $B_{ij} \sim \mathrm{Bernoulli}(\gamma)$ and
   $G_{ij} \sim \mathcal{N}(0, (k \gamma)^{-1})$), its unnormalized isotropic counterpart
   `IsSparseSubgaussianIsotropicMatrix`, and the canonical product-measure construction
   `SparseSubgaussianSampleSpace`, `sparseSubgaussianMeasure`, `canonicalSparseProjector`.

## Main declarations

- `frobeniusInner`, `congruenceMap`, `liftMap`, `frobeniusInner_congruenceMap`,
  `frobeniusInner_liftMap`, `PosDef.congruenceMap_of_surjective`.
- `SdpData`, `SdpData.project`, `SdpData.primalObj`, `SdpData.dualObj`,
  `SdpData.IsPrimalFeasible`, `SdpData.IsDualFeasible`, `SdpData.primalOptVal`,
  `SdpData.dualOptVal`, `SdpData.IsPrimalOptimal`, `SdpData.IsDualOptimal`,
  `SdpData.IsEpsFeasible`.
- `DualBounds`, `RegPrimalVar`, `regPrimalObj`, `IsRegPrimalFeasible`, `IsRegPrimalSlater`,
  `IsRegDualFeasible`, `regPrimalOptVal`, `regDualOptVal`, `auxRhs`, `SdpData.auxProjected`.
- `IsSparseSubgaussianProjector`, `IsSparseSubgaussianIsotropicMatrix`,
  `SparseSubgaussianSampleSpace`, `sparseSubgaussianMeasure`, `canonicalSparseProjector`,
  `isSparseSubgaussianProjector_canonical`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{sec: RP for SDP}`, lines 200–253): `frobeniusInner`, `congruenceMap`,
  `liftMap`, `SdpData`, `SdpData.project`, primal/dual pairs `(\mathcal{P})`, `(\mathcal{D})`,
  `(\mathcal{RP})`, `(\mathcal{RD})`.
- Section 3 (`\label{sec: properties sub-gaussian RPs}`, lines 298–305, 318, 328, 389, 464):
  `IsSparseSubgaussianProjector`, `IsSparseSubgaussianIsotropicMatrix`, and canonical product
  measure construction.
- Section 4 (`\label{sec: feasibility and optimality bound}`, lines 590, 685–718, 739–744,
  825–852): `SdpData.IsEpsFeasible`, `DualBounds`, `RegPrimalVar`, `regPrimalObj`,
  `IsRegPrimalFeasible`, `IsRegPrimalSlater`, `IsRegDualFeasible`, `auxRhs`,
  `SdpData.auxProjected`.
-/

@[expose] public section

namespace Papers.arxiv_2406_14249

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal unitInterval

/-! ### 1. Frobenius Inner Product, Congruence Projection, and Lifting Maps -/

section FrobeniusAndCongruence

/-- The real Frobenius trace inner product `\langle A, B \rangle = \mathrm{tr}(A^\top B)` on
`p × q` real matrices. -/
def frobeniusInner {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℝ) : ℝ :=
  (Aᵀ * B).trace

/-- Definitional trace formula for `frobeniusInner`. -/
lemma frobeniusInner_def {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℝ) :
    frobeniusInner A B = (Aᵀ * B).trace := rfl

/-- Bridge from `frobeniusInner` to `Matrix.frobeniusBilin`. -/
theorem frobeniusInner_eq_frobeniusBilin {p q : Type*} [Fintype p] [Fintype q]
    (A B : Matrix p q ℝ) : frobeniusInner A B = Matrix.frobeniusBilin p q A B := by
  rw [frobeniusInner_def, Matrix.frobeniusBilin_eq_trace_transpose_mul]

/-- Entrywise sum formula for `frobeniusInner`. -/
theorem frobeniusInner_eq_sum {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℝ) :
    frobeniusInner A B = ∑ i : p, ∑ j : q, A i j * B i j := by
  rw [frobeniusInner_eq_frobeniusBilin, Matrix.frobeniusBilin_apply]

open scoped Matrix.Norms.Frobenius in
/-- Bridge from `frobeniusInner` to the scoped `Matrix.Norms.Frobenius` Hilbert inner product. -/
theorem frobeniusInner_eq_inner {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℝ) :
    frobeniusInner A B = inner ℝ A B := by
  rw [frobeniusInner_eq_sum, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Symmetry of `frobeniusInner`. -/
theorem frobeniusInner_symm {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℝ) :
    frobeniusInner A B = frobeniusInner B A := by
  simp only [frobeniusInner_eq_sum, mul_comm]

/-- Left additivity of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_add_left {p q : Type*} [Fintype p] [Fintype q]
    (A₁ A₂ B : Matrix p q ℝ) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp only [frobeniusInner_eq_frobeniusBilin, map_add, LinearMap.add_apply]

/-- Right additivity of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_add_right {p q : Type*} [Fintype p] [Fintype q]
    (A B₁ B₂ : Matrix p q ℝ) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  simp only [frobeniusInner_eq_frobeniusBilin, map_add]

/-- Left subtraction of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_sub_left {p q : Type*} [Fintype p] [Fintype q]
    (A₁ A₂ B : Matrix p q ℝ) :
    frobeniusInner (A₁ - A₂) B = frobeniusInner A₁ B - frobeniusInner A₂ B := by
  simp only [frobeniusInner_eq_frobeniusBilin, map_sub, LinearMap.sub_apply]

/-- Right subtraction of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_sub_right {p q : Type*} [Fintype p] [Fintype q]
    (A B₁ B₂ : Matrix p q ℝ) :
    frobeniusInner A (B₁ - B₂) = frobeniusInner A B₁ - frobeniusInner A B₂ := by
  simp only [frobeniusInner_eq_frobeniusBilin, map_sub]

/-- Left scalar linearity of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_smul_left {p q : Type*} [Fintype p] [Fintype q]
    (c : ℝ) (A B : Matrix p q ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp only [frobeniusInner_eq_frobeniusBilin, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Right scalar linearity of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_smul_right {p q : Type*} [Fintype p] [Fintype q]
    (c : ℝ) (A B : Matrix p q ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  simp only [frobeniusInner_eq_frobeniusBilin, map_smul, smul_eq_mul]

/-- Left zero vanishing of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_zero_left {p q : Type*} [Fintype p] [Fintype q]
    (B : Matrix p q ℝ) : frobeniusInner 0 B = 0 := by
  simp only [frobeniusInner_eq_frobeniusBilin, map_zero, LinearMap.zero_apply]

/-- Right zero vanishing of `frobeniusInner`. -/
@[simp] theorem frobeniusInner_zero_right {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) : frobeniusInner A 0 = 0 := by
  simp only [frobeniusInner_eq_frobeniusBilin, map_zero]

/-- Left finite-sum linearity of `frobeniusInner`. -/
theorem frobeniusInner_sum_left {ι p q : Type*} [Fintype p] [Fintype q]
    (s : Finset ι) (f : ι → Matrix p q ℝ) (B : Matrix p q ℝ) :
    frobeniusInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobeniusInner (f i) B := by
  simp only [frobeniusInner_eq_frobeniusBilin, map_sum, LinearMap.sum_apply]

/-- Right finite-sum linearity of `frobeniusInner`. -/
theorem frobeniusInner_sum_right {ι p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) (s : Finset ι) (f : ι → Matrix p q ℝ) :
    frobeniusInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobeniusInner A (f i) := by
  simp only [frobeniusInner_eq_frobeniusBilin, map_sum]

/-- Self-pairing under `frobeniusInner` is nonnegative. -/
theorem frobeniusInner_self_nonneg {p q : Type*} [Fintype p] [Fintype q] (A : Matrix p q ℝ) :
    0 ≤ frobeniusInner A A := by
  rw [frobeniusInner_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- Self-pairing under `frobeniusInner` equals the squared Frobenius norm. -/
theorem frobeniusInner_self_eq_norm_sq {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) : frobeniusInner A A = ‖A‖ ^ 2 := by
  rw [frobeniusInner_eq_frobeniusBilin, Matrix.frobeniusBilin_self_eq_norm_sq]

/-- For symmetric `A`, `frobeniusInner A B = (A * B).trace`. -/
theorem frobeniusInner_eq_trace_mul_of_isSymm {p : Type*} [Fintype p]
    {A B : Matrix p p ℝ} (hA : A.IsSymm) : frobeniusInner A B = (A * B).trace := by
  rw [frobeniusInner_def, hA.eq]

/-- The congruence projection linear map `\phi_P(A) = P A P^\top` from `n × n` to `k × k` real
matrices. -/
def congruenceMap {k n : Type*} [Fintype n] (P : Matrix k n ℝ) :
    Matrix n n ℝ →ₗ[ℝ] Matrix k k ℝ where
  toFun A := P * A * Pᵀ
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Definitional expansion of `congruenceMap`. -/
lemma congruenceMap_def {k n : Type*} [Fintype n] (P : Matrix k n ℝ) (A : Matrix n n ℝ) :
    congruenceMap P A = P * A * Pᵀ := rfl

/-- Evaluation formula for `congruenceMap`. -/
@[simp, grind =] theorem congruenceMap_apply {k n : Type*} [Fintype n]
    (P : Matrix k n ℝ) (A : Matrix n n ℝ) :
    congruenceMap P A = P * A * Pᵀ := rfl

/-- Transpose commutation of `congruenceMap`. -/
theorem congruenceMap_transpose {k n : Type*} [Fintype n]
    (P : Matrix k n ℝ) (A : Matrix n n ℝ) :
    (congruenceMap P A)ᵀ = congruenceMap P Aᵀ := by
  simp only [congruenceMap_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- Symmetry preservation of `congruenceMap`. -/
theorem IsSymm.congruenceMap {k n : Type*} [Fintype n]
    {P : Matrix k n ℝ} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (congruenceMap P A).IsSymm := by
  rw [Matrix.IsSymm, congruenceMap_transpose, hA.eq]

/-- Positive semidefiniteness preservation of `congruenceMap`. -/
theorem PosSemidef.congruenceMap {k n : Type*} [Finite k] [Fintype n]
    {P : Matrix k n ℝ} {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (congruenceMap P A).PosSemidef := by
  rw [congruenceMap_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.mul_mul_conjTranspose_same P

/-- Positive definiteness preservation of `congruenceMap` under full row rank
(`Function.Surjective P.mulVec`). -/
theorem PosDef.congruenceMap_of_surjective {k n : Type*} [Finite k] [Fintype n]
    {P : Matrix k n ℝ} (hP : Function.Surjective P.mulVec) {X : Matrix n n ℝ} (hX : X.PosDef) :
    (congruenceMap P X).PosDef := by
  have := Fintype.ofFinite k
  have hinj : Function.Injective P.vecMul := by
    intro x y hxy
    obtain ⟨w, hw⟩ := hP (x - y)
    have hdot : (x - y) ⬝ᵥ (x - y) = 0 := by
      calc (x - y) ⬝ᵥ (x - y)
          = (x - y) ⬝ᵥ (P *ᵥ w) := by rw [hw]
        _ = ((x - y) ᵥ* P) ⬝ᵥ w := by rw [Matrix.dotProduct_mulVec]
        _ = (x ᵥ* P - y ᵥ* P) ⬝ᵥ w := by rw [Matrix.sub_vecMul]
        _ = 0 := by
          have hxy' : x ᵥ* P = y ᵥ* P := hxy
          rw [hxy', sub_self, zero_dotProduct]
    exact sub_eq_zero.mp (funext fun i ↦ by
      have hnonneg : ∀ j : k, 0 ≤ (x j - y j) * (x j - y j) := fun _ ↦ mul_self_nonneg _
      have hi : (x i - y i) * (x i - y i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hdot i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi)
  rw [congruenceMap_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hX.mul_mul_conjTranspose_same hinj

/-- The adjoint lifting linear map `Y \mapsto P^\top Y P` from `k × k` to `n × n` real
matrices. -/
def liftMap {k n : Type*} [Fintype k] (P : Matrix k n ℝ) :
    Matrix k k ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun Y := Pᵀ * Y * P
  map_add' Y₁ Y₂ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Y := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Definitional expansion of `liftMap`. -/
lemma liftMap_def {k n : Type*} [Fintype k] (P : Matrix k n ℝ) (Y : Matrix k k ℝ) :
    liftMap P Y = Pᵀ * Y * P := rfl

/-- Evaluation formula for `liftMap`. -/
@[simp, grind =] theorem liftMap_apply {k n : Type*} [Fintype k]
    (P : Matrix k n ℝ) (Y : Matrix k k ℝ) :
    liftMap P Y = Pᵀ * Y * P := rfl

/-- Transpose commutation of `liftMap`. -/
theorem liftMap_transpose {k n : Type*} [Fintype k]
    (P : Matrix k n ℝ) (Y : Matrix k k ℝ) :
    (liftMap P Y)ᵀ = liftMap P Yᵀ := by
  simp only [liftMap_apply, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Symmetry preservation of `liftMap`. -/
theorem IsSymm.liftMap {k n : Type*} [Fintype k]
    {P : Matrix k n ℝ} {Y : Matrix k k ℝ} (hY : Y.IsSymm) :
    (liftMap P Y).IsSymm := by
  rw [Matrix.IsSymm, liftMap_transpose, hY.eq]

/-- Positive semidefiniteness preservation of `liftMap`. -/
theorem PosSemidef.liftMap {k n : Type*} [Fintype k] [Finite n]
    {P : Matrix k n ℝ} {Y : Matrix k k ℝ} (hY : Y.PosSemidef) :
    (liftMap P Y).PosSemidef := by
  rw [liftMap_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hY.conjTranspose_mul_mul_same P

/-- Adjoint identity between `congruenceMap` and `liftMap` under `frobeniusInner`:
`\langle P A P^\top, Y \rangle = \langle A, P^\top Y P \rangle`. -/
theorem frobeniusInner_congruenceMap {k n : Type*} [Fintype k] [Fintype n]
    (P : Matrix k n ℝ) (A : Matrix n n ℝ) (Y : Matrix k k ℝ) :
    frobeniusInner (congruenceMap P A) Y = frobeniusInner A (liftMap P Y) := by
  simp only [frobeniusInner_def, congruenceMap_apply, liftMap_apply, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc (P * (Aᵀ * Pᵀ) * Y).trace
      = (P * (Aᵀ * (Pᵀ * Y))).trace := by simp only [Matrix.mul_assoc]
    _ = (Aᵀ * (Pᵀ * Y) * P).trace := Matrix.trace_mul_comm P (Aᵀ * (Pᵀ * Y))
    _ = (Aᵀ * (Pᵀ * Y * P)).trace := by simp only [Matrix.mul_assoc]

/-- Adjoint identity in dual form:
`\langle C, P^\top Y P \rangle = \langle P C P^\top, Y \rangle`. -/
theorem frobeniusInner_liftMap {k n : Type*} [Fintype k] [Fintype n]
    (P : Matrix k n ℝ) (C : Matrix n n ℝ) (Y : Matrix k k ℝ) :
    frobeniusInner C (liftMap P Y) = frobeniusInner (congruenceMap P C) Y :=
  (frobeniusInner_congruenceMap P C Y).symm

end FrobeniusAndCongruence

/-! ### 2. Original and Projected Semidefinite Programs -/

section SdpPrograms

/-- Data specifying a standard-form semidefinite program `(P)` and its dual `(D)` in dimension
`n` with `m` linear equality constraints. -/
@[ext] structure SdpData (n m : ℕ) where
  /-- Objective cost matrix `C ∈ ℝ^{n × n}`. -/
  C : Matrix (Fin n) (Fin n) ℝ
  /-- Constraint matrices `A_i ∈ ℝ^{n × n}` for `i : Fin m`. -/
  A : Fin m → Matrix (Fin n) (Fin n) ℝ
  /-- Right-hand side vector `b ∈ ℝ^m`. -/
  b : Fin m → ℝ

namespace SdpData

variable {n k m : ℕ}

/-- Symmetry predicate for SDP problem data (`C` and every `A i` are symmetric). -/
def IsSymmetric (S : SdpData n m) : Prop :=
  S.C.IsSymm ∧ ∀ i : Fin m, (S.A i).IsSymm

/-- Definitional unfolding of `SdpData.IsSymmetric`. -/
lemma isSymmetric_def (S : SdpData n m) :
    S.IsSymmetric = (S.C.IsSymm ∧ ∀ i : Fin m, (S.A i).IsSymm) := rfl

/-- Projected SDP data `(RP)` and `(RD)` obtained by applying `congruenceMap P` to `C` and each
`A_i`, keeping `b` unchanged. -/
def project (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) : SdpData k m where
  C := congruenceMap P S.C
  A i := congruenceMap P (S.A i)
  b := S.b

/-- Definitional projection equality for `SdpData.project`. -/
lemma project_def (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) :
    S.project P = ⟨congruenceMap P S.C, fun i ↦ congruenceMap P (S.A i), S.b⟩ := rfl

@[simp, grind =] lemma project_C (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) :
    (S.project P).C = congruenceMap P S.C := rfl

@[simp, grind =] lemma project_A (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) (i : Fin m) :
    (S.project P).A i = congruenceMap P (S.A i) := rfl

@[simp, grind =] lemma project_b (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) :
    (S.project P).b = S.b := rfl

/-- Congruence projection preserves symmetry of SDP data. -/
theorem IsSymmetric.project {S : SdpData n m} (hS : S.IsSymmetric)
    (P : Matrix (Fin k) (Fin n) ℝ) : (S.project P).IsSymmetric :=
  ⟨IsSymm.congruenceMap hS.1, fun i ↦ IsSymm.congruenceMap (hS.2 i)⟩

/-- Primal SDP objective `\langle C, X \rangle`. -/
def primalObj (S : SdpData n m) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobeniusInner S.C X

/-- Definitional formula for `SdpData.primalObj`. -/
lemma primalObj_def (S : SdpData n m) (X : Matrix (Fin n) (Fin n) ℝ) :
    S.primalObj X = frobeniusInner S.C X := rfl

/-- Dual SDP objective `b^\top y = \sum_i b_i y_i`. -/
def dualObj (S : SdpData n m) (y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, S.b i * y i

/-- Definitional formula for `SdpData.dualObj`. -/
lemma dualObj_def (S : SdpData n m) (y : Fin m → ℝ) :
    S.dualObj y = ∑ i : Fin m, S.b i * y i := rfl

/-- Projecting an SDP leaves the dual objective function unchanged. -/
@[simp] theorem dualObj_project (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (y : Fin m → ℝ) : (S.project P).dualObj y = S.dualObj y := rfl

/-- Primal feasibility of `X` for `(P)`: `X ⪰ 0` and `\langle A_i, X \rangle = b_i` for all
`i`. -/
def IsPrimalFeasible (S : SdpData n m) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ ∀ i : Fin m, frobeniusInner (S.A i) X = S.b i

/-- Definitional characterization of `SdpData.IsPrimalFeasible`. -/
lemma isPrimalFeasible_def (S : SdpData n m) (X : Matrix (Fin n) (Fin n) ℝ) :
    S.IsPrimalFeasible X = (X.PosSemidef ∧ ∀ i : Fin m, frobeniusInner (S.A i) X = S.b i) := rfl

/-- The primal feasible set `F_{(P)}`. -/
def primalFeasibleSet (S : SdpData n m) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | S.IsPrimalFeasible X}

/-- Definitional set equality for `SdpData.primalFeasibleSet`. -/
lemma primalFeasibleSet_def (S : SdpData n m) :
    S.primalFeasibleSet = {X | S.IsPrimalFeasible X} := rfl

/-- Membership characterization for `SdpData.primalFeasibleSet`. -/
@[simp, grind =] lemma mem_primalFeasibleSet_iff (S : SdpData n m)
    {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ S.primalFeasibleSet ↔ X.PosSemidef ∧ ∀ i : Fin m, frobeniusInner (S.A i) X = S.b i :=
  .rfl

/-- Primal feasibility of `Y` for the projected problem `(RP)`. -/
def IsProjectedPrimalFeasible (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (S.project P).IsPrimalFeasible Y

/-- Definitional equivalence between `IsProjectedPrimalFeasible` and
`(S.project P).IsPrimalFeasible`. -/
lemma isProjectedPrimalFeasible_def (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin k) (Fin k) ℝ) :
    S.IsProjectedPrimalFeasible P Y = (S.project P).IsPrimalFeasible Y := rfl

/-- The projected primal feasible set `F_{(RP)}` in `ℝ^{k × k}`. -/
def projectedPrimalFeasibleSet (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) :
    Set (Matrix (Fin k) (Fin k) ℝ) :=
  (S.project P).primalFeasibleSet

/-- Definitional equality for `SdpData.projectedPrimalFeasibleSet`. -/
lemma projectedPrimalFeasibleSet_def (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) :
    S.projectedPrimalFeasibleSet P = (S.project P).primalFeasibleSet := rfl

/-- The lifted projected primal feasible set `\{P^\top Y P : Y \in F_{(RP)}\}` in `ℝ^{n × n}`.
-/
def liftedProjectedPrimalFeasibleSet (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  liftMap P '' (S.project P).primalFeasibleSet

/-- Definitional equality for `SdpData.liftedProjectedPrimalFeasibleSet`. -/
lemma liftedProjectedPrimalFeasibleSet_def (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) :
    S.liftedProjectedPrimalFeasibleSet P = liftMap P '' (S.project P).primalFeasibleSet := rfl

/-- Dual feasibility of `y` for `(D)`: `C - \sum_i y_i A_i ⪰ 0` in the Loewner order. -/
def IsDualFeasible (S : SdpData n m) (y : Fin m → ℝ) : Prop :=
  (S.C - ∑ i : Fin m, y i • S.A i).PosSemidef

/-- Definitional characterization of `SdpData.IsDualFeasible`. -/
lemma isDualFeasible_def (S : SdpData n m) (y : Fin m → ℝ) :
    S.IsDualFeasible y = (S.C - ∑ i : Fin m, y i • S.A i).PosSemidef := rfl

/-- The dual feasible set `F_{(D)}`. -/
def dualFeasibleSet (S : SdpData n m) : Set (Fin m → ℝ) :=
  {y | S.IsDualFeasible y}

/-- Definitional set equality for `SdpData.dualFeasibleSet`. -/
lemma dualFeasibleSet_def (S : SdpData n m) :
    S.dualFeasibleSet = {y | S.IsDualFeasible y} := rfl

/-- Membership characterization for `SdpData.dualFeasibleSet`. -/
@[simp, grind =] lemma mem_dualFeasibleSet_iff (S : SdpData n m) {y : Fin m → ℝ} :
    y ∈ S.dualFeasibleSet ↔ (S.C - ∑ i : Fin m, y i • S.A i).PosSemidef := .rfl

/-- Dual feasibility of `z` for the projected dual `(RD)`. -/
def IsProjectedDualFeasible (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (z : Fin m → ℝ) : Prop :=
  (S.project P).IsDualFeasible z

/-- Definitional equivalence between `IsProjectedDualFeasible` and `(S.project P).IsDualFeasible`.
-/
lemma isProjectedDualFeasible_def (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (z : Fin m → ℝ) :
    S.IsProjectedDualFeasible P z = (S.project P).IsDualFeasible z := rfl

/-- The projected dual feasible set `F_{(RD)}`. -/
def projectedDualFeasibleSet (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) :
    Set (Fin m → ℝ) :=
  (S.project P).dualFeasibleSet

/-- Definitional equality for `SdpData.projectedDualFeasibleSet`. -/
lemma projectedDualFeasibleSet_def (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ) :
    S.projectedDualFeasibleSet P = (S.project P).dualFeasibleSet := rfl

/-- Extended-real primal optimal value `\inf_{X \in F_{(P)}} \langle C, X \rangle`. -/
noncomputable def primalOptVal (S : SdpData n m) : EReal :=
  sInf ((fun X ↦ (S.primalObj X : EReal)) '' S.primalFeasibleSet)

/-- Definitional `sInf` formula for `SdpData.primalOptVal`. -/
lemma primalOptVal_def (S : SdpData n m) :
    S.primalOptVal = sInf ((fun X ↦ (S.primalObj X : EReal)) '' S.primalFeasibleSet) := rfl

/-- Extended-real dual optimal value `\sup_{y \in F_{(D)}} b^\top y`. -/
noncomputable def dualOptVal (S : SdpData n m) : EReal :=
  sSup ((fun y ↦ (S.dualObj y : EReal)) '' S.dualFeasibleSet)

/-- Definitional `sSup` formula for `SdpData.dualOptVal`. -/
lemma dualOptVal_def (S : SdpData n m) :
    S.dualOptVal = sSup ((fun y ↦ (S.dualObj y : EReal)) '' S.dualFeasibleSet) := rfl

/-- Every primal feasible matrix upper-bounds `S.primalOptVal`. -/
theorem primalOptVal_le_of_mem {S : SdpData n m} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ S.primalFeasibleSet) : S.primalOptVal ≤ (S.primalObj X : EReal) :=
  sInf_le ⟨X, hX, rfl⟩

/-- Universal lower-bound characterization of `S.primalOptVal`. -/
theorem le_primalOptVal_iff {S : SdpData n m} {v : EReal} :
    v ≤ S.primalOptVal ↔ ∀ X ∈ S.primalFeasibleSet, v ≤ (S.primalObj X : EReal) := by
  rw [primalOptVal_def, le_sInf_iff, Set.forall_mem_image]

/-- Every dual feasible vector lower-bounds `S.dualOptVal`. -/
theorem le_dualOptVal_of_mem {S : SdpData n m} {y : Fin m → ℝ}
    (hy : y ∈ S.dualFeasibleSet) : (S.dualObj y : EReal) ≤ S.dualOptVal :=
  le_sSup ⟨y, hy, rfl⟩

/-- Universal upper-bound characterization of `S.dualOptVal`. -/
theorem dualOptVal_le_iff {S : SdpData n m} {v : EReal} :
    S.dualOptVal ≤ v ↔ ∀ y ∈ S.dualFeasibleSet, (S.dualObj y : EReal) ≤ v := by
  rw [dualOptVal_def, sSup_le_iff, Set.forall_mem_image]

/-- Primal optimality predicate for `(P)`. -/
def IsPrimalOptimal (S : SdpData n m) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X ∈ S.primalFeasibleSet ∧ ∀ X' ∈ S.primalFeasibleSet, S.primalObj X ≤ S.primalObj X'

/-- Definitional unfolding of `SdpData.IsPrimalOptimal`. -/
lemma isPrimalOptimal_def (S : SdpData n m) (X : Matrix (Fin n) (Fin n) ℝ) :
    S.IsPrimalOptimal X =
      (X ∈ S.primalFeasibleSet ∧ ∀ X' ∈ S.primalFeasibleSet, S.primalObj X ≤ S.primalObj X') :=
  rfl

/-- Primal optimality is equivalent to primal feasibility and attainment of `S.primalOptVal`. -/
theorem isPrimalOptimal_iff_primalOptVal_eq {S : SdpData n m}
    {X : Matrix (Fin n) (Fin n) ℝ} :
    S.IsPrimalOptimal X ↔ X ∈ S.primalFeasibleSet ∧ S.primalOptVal = (S.primalObj X : EReal) :=
  ⟨fun ⟨hX, hle⟩ ↦ ⟨hX, le_antisymm (primalOptVal_le_of_mem hX)
    (le_primalOptVal_iff.mpr fun _ hX' ↦ EReal.coe_le_coe_iff.mpr (hle _ hX'))⟩,
   fun ⟨hX, heq⟩ ↦ ⟨hX, fun _ hX' ↦ EReal.coe_le_coe_iff.mp (heq ▸ primalOptVal_le_of_mem hX')⟩⟩

/-- Dual optimality predicate for `(D)`. -/
def IsDualOptimal (S : SdpData n m) (y : Fin m → ℝ) : Prop :=
  y ∈ S.dualFeasibleSet ∧ ∀ y' ∈ S.dualFeasibleSet, S.dualObj y' ≤ S.dualObj y

/-- Definitional unfolding of `SdpData.IsDualOptimal`. -/
lemma isDualOptimal_def (S : SdpData n m) (y : Fin m → ℝ) :
    S.IsDualOptimal y =
      (y ∈ S.dualFeasibleSet ∧ ∀ y' ∈ S.dualFeasibleSet, S.dualObj y' ≤ S.dualObj y) := rfl

/-- Dual optimality is equivalent to dual feasibility and attainment of `S.dualOptVal`. -/
theorem isDualOptimal_iff_dualOptVal_eq {S : SdpData n m} {y : Fin m → ℝ} :
    S.IsDualOptimal y ↔ y ∈ S.dualFeasibleSet ∧ S.dualOptVal = (S.dualObj y : EReal) :=
  ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, le_antisymm
    (dualOptVal_le_iff.mpr fun _ hy' ↦ EReal.coe_le_coe_iff.mpr (hle _ hy'))
    (le_dualOptVal_of_mem hy)⟩,
   fun ⟨hy, heq⟩ ↦ ⟨hy, fun _ hy' ↦ EReal.coe_le_coe_iff.mp (heq ▸ le_dualOptVal_of_mem hy')⟩⟩

/-- `ε`-feasibility of a single matrix `X` for `S`: `X ⪰ 0` and
`b_i - ε ≤ \langle A_i, X \rangle ≤ b_i + ε` for every constraint `i`. -/
def IsEpsFeasibleFor (S : SdpData n m) (ε : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧
    ∀ i : Fin m, S.b i - ε ≤ frobeniusInner (S.A i) X ∧ frobeniusInner (S.A i) X ≤ S.b i + ε

/-- Definitional unfolding of `SdpData.IsEpsFeasibleFor`. -/
lemma isEpsFeasibleFor_def (S : SdpData n m) (ε : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    S.IsEpsFeasibleFor ε X = (X.PosSemidef ∧ ∀ i : Fin m,
      S.b i - ε ≤ frobeniusInner (S.A i) X ∧ frobeniusInner (S.A i) X ≤ S.b i + ε) := rfl

/-- `ε`-feasibility of `S`: existence of an `ε`-feasible PSD matrix `X`. -/
def IsEpsFeasible (S : SdpData n m) (ε : ℝ) : Prop :=
  ∃ X : Matrix (Fin n) (Fin n) ℝ, S.IsEpsFeasibleFor ε X

/-- Definitional unfolding of `SdpData.IsEpsFeasible`. -/
lemma isEpsFeasible_def (S : SdpData n m) (ε : ℝ) :
    S.IsEpsFeasible ε = ∃ X : Matrix (Fin n) (Fin n) ℝ, S.IsEpsFeasibleFor ε X := rfl

end SdpData

end SdpPrograms

/-! ### 3. Dual-Bounded Regularized and Auxiliary Programs -/

section RegularizedPrograms

/-- Lower and upper bounds `(lb_i, ub_i)` on the dual variables `y_i` of `(P_λ)` and `(D_λ)`. -/
@[ext] structure DualBounds (m : ℕ) where
  /-- Lower bounds `lb_i`. -/
  lb : Fin m → ℝ
  /-- Upper bounds `ub_i`. -/
  ub : Fin m → ℝ

/-- Validity of `DualBounds`: `lb_i ≤ ub_i` for every `i`. -/
def DualBounds.Valid {m : ℕ} (B : DualBounds m) : Prop :=
  ∀ i : Fin m, B.lb i ≤ B.ub i

/-- Definitional unfolding of `DualBounds.Valid`. -/
lemma DualBounds.valid_def {m : ℕ} (B : DualBounds m) :
    B.Valid = (∀ i : Fin m, B.lb i ≤ B.ub i) := rfl

/-- Strict validity of `DualBounds`: `lb_i < ub_i` for every `i`. -/
def DualBounds.StrictValid {m : ℕ} (B : DualBounds m) : Prop :=
  ∀ i : Fin m, B.lb i < B.ub i

/-- Definitional unfolding of `DualBounds.StrictValid`. -/
lemma DualBounds.strictValid_def {m : ℕ} (B : DualBounds m) :
    B.StrictValid = (∀ i : Fin m, B.lb i < B.ub i) := rfl

/-- Primal variable `(X, \bar{\lambda}, \underline{\lambda})` for the dual-bounded regularized
SDP `(P_λ)`. -/
@[ext] structure RegPrimalVar (n m : ℕ) where
  /-- Matrix variable `X ∈ ℝ^{n × n}`. -/
  X : Matrix (Fin n) (Fin n) ℝ
  /-- Upper-bound dual slack multipliers `\bar{\lambda} ∈ ℝ^m`. -/
  lamUpper : Fin m → ℝ
  /-- Lower-bound dual slack multipliers `\underline{\lambda} ∈ ℝ^m`. -/
  lamLower : Fin m → ℝ

/-- Lifting a regularized primal variable `(Y, \bar{\lambda}, \underline{\lambda})` from `ℝ^{k × k}`
to `ℝ^{n × n}` via `liftMap P`. -/
def RegPrimalVar.lift {k n m : ℕ} (V : RegPrimalVar k m)
    (P : Matrix (Fin k) (Fin n) ℝ) : RegPrimalVar n m where
  X := liftMap P V.X
  lamUpper := V.lamUpper
  lamLower := V.lamLower

/-- Definitional formula for `RegPrimalVar.lift`. -/
lemma RegPrimalVar.lift_def {k n m : ℕ} (V : RegPrimalVar k m)
    (P : Matrix (Fin k) (Fin n) ℝ) :
    V.lift P = ⟨liftMap P V.X, V.lamUpper, V.lamLower⟩ := rfl

@[simp, grind =] lemma RegPrimalVar.lift_X {k n m : ℕ} (V : RegPrimalVar k m)
    (P : Matrix (Fin k) (Fin n) ℝ) : (V.lift P).X = liftMap P V.X := rfl

@[simp, grind =] lemma RegPrimalVar.lift_lamUpper {k n m : ℕ} (V : RegPrimalVar k m)
    (P : Matrix (Fin k) (Fin n) ℝ) : (V.lift P).lamUpper = V.lamUpper := rfl

@[simp, grind =] lemma RegPrimalVar.lift_lamLower {k n m : ℕ} (V : RegPrimalVar k m)
    (P : Matrix (Fin k) (Fin n) ℝ) : (V.lift P).lamLower = V.lamLower := rfl

section RegDefs

variable {n k m : ℕ}

/-- Objective of the dual-bounded regularized primal program `(P_λ)`:
`\langle C, X \rangle + \sum_i \bar{\lambda}_i ub_i - \sum_i \underline{\lambda}_i lb_i`. -/
def regPrimalObj (S : SdpData n m) (B : DualBounds m) (V : RegPrimalVar n m) : ℝ :=
  frobeniusInner S.C V.X + (∑ i : Fin m, V.lamUpper i * B.ub i) -
    ∑ i : Fin m, V.lamLower i * B.lb i

/-- Definitional formula for `regPrimalObj`. -/
lemma regPrimalObj_def (S : SdpData n m) (B : DualBounds m) (V : RegPrimalVar n m) :
    regPrimalObj S B V = frobeniusInner S.C V.X + (∑ i : Fin m, V.lamUpper i * B.ub i) -
      ∑ i : Fin m, V.lamLower i * B.lb i := rfl

/-- Primal feasibility predicate for the regularized SDP `(P_λ)`:
`X ⪰ 0`, `\bar{\lambda}_i ≥ 0`, `\underline{\lambda}_i ≥ 0`, and
`\langle A_i, X \rangle + \bar{\lambda}_i - \underline{\lambda}_i = b_i`. -/
def IsRegPrimalFeasible (S : SdpData n m) (V : RegPrimalVar n m) : Prop :=
  V.X.PosSemidef ∧ (∀ i : Fin m, 0 ≤ V.lamUpper i) ∧ (∀ i : Fin m, 0 ≤ V.lamLower i) ∧
    ∀ i : Fin m, frobeniusInner (S.A i) V.X + V.lamUpper i - V.lamLower i = S.b i

/-- Definitional unfolding of `IsRegPrimalFeasible`. -/
lemma isRegPrimalFeasible_def (S : SdpData n m) (V : RegPrimalVar n m) :
    IsRegPrimalFeasible S V =
      (V.X.PosSemidef ∧ (∀ i : Fin m, 0 ≤ V.lamUpper i) ∧ (∀ i : Fin m, 0 ≤ V.lamLower i) ∧
        ∀ i : Fin m, frobeniusInner (S.A i) V.X + V.lamUpper i - V.lamLower i = S.b i) := rfl

/-- Feasible set of the regularized primal program `(P_λ)`. -/
def regPrimalFeasibleSet (S : SdpData n m) : Set (RegPrimalVar n m) :=
  {V | IsRegPrimalFeasible S V}

/-- Definitional set equality for `regPrimalFeasibleSet`. -/
lemma regPrimalFeasibleSet_def (S : SdpData n m) :
    regPrimalFeasibleSet S = {V | IsRegPrimalFeasible S V} := rfl

/-- Membership characterization for `regPrimalFeasibleSet`. -/
@[simp, grind =] lemma mem_regPrimalFeasibleSet_iff (S : SdpData n m) {V : RegPrimalVar n m} :
    V ∈ regPrimalFeasibleSet S ↔
      V.X.PosSemidef ∧ (∀ i : Fin m, 0 ≤ V.lamUpper i) ∧ (∀ i : Fin m, 0 ≤ V.lamLower i) ∧
        ∀ i : Fin m, frobeniusInner (S.A i) V.X + V.lamUpper i - V.lamLower i = S.b i := .rfl

/-- Interior Slater condition for `(P_λ)`: existence of `(X, \bar{\lambda}, \underline{\lambda})`
with `X ≻ 0`, `\bar{\lambda}_i > 0`, `\underline{\lambda}_i > 0`, and
`\langle A_i, X \rangle + \bar{\lambda}_i - \underline{\lambda}_i = b_i`. -/
def IsRegPrimalSlater (S : SdpData n m) : Prop :=
  ∃ V : RegPrimalVar n m, V.X.PosDef ∧ (∀ i : Fin m, 0 < V.lamUpper i) ∧
    (∀ i : Fin m, 0 < V.lamLower i) ∧
    ∀ i : Fin m, frobeniusInner (S.A i) V.X + V.lamUpper i - V.lamLower i = S.b i

/-- Definitional unfolding of `IsRegPrimalSlater`. -/
lemma isRegPrimalSlater_def (S : SdpData n m) :
    IsRegPrimalSlater S = (∃ V : RegPrimalVar n m, V.X.PosDef ∧
      (∀ i : Fin m, 0 < V.lamUpper i) ∧ (∀ i : Fin m, 0 < V.lamLower i) ∧
      ∀ i : Fin m, frobeniusInner (S.A i) V.X + V.lamUpper i - V.lamLower i = S.b i) := rfl

/-- Dual feasibility predicate for `(D_λ)`: `C - \sum_i y_i A_i ⪰ 0` and `lb_i ≤ y_i ≤ ub_i`. -/
def IsRegDualFeasible (S : SdpData n m) (B : DualBounds m) (y : Fin m → ℝ) : Prop :=
  (S.C - ∑ i : Fin m, y i • S.A i).PosSemidef ∧ ∀ i : Fin m, B.lb i ≤ y i ∧ y i ≤ B.ub i

/-- Definitional unfolding of `IsRegDualFeasible`. -/
lemma isRegDualFeasible_def (S : SdpData n m) (B : DualBounds m) (y : Fin m → ℝ) :
    IsRegDualFeasible S B y =
      ((S.C - ∑ i : Fin m, y i • S.A i).PosSemidef ∧
        ∀ i : Fin m, B.lb i ≤ y i ∧ y i ≤ B.ub i) := rfl

/-- Feasible set of the regularized dual program `(D_λ)`. -/
def regDualFeasibleSet (S : SdpData n m) (B : DualBounds m) : Set (Fin m → ℝ) :=
  {y | IsRegDualFeasible S B y}

/-- Definitional set equality for `regDualFeasibleSet`. -/
lemma regDualFeasibleSet_def (S : SdpData n m) (B : DualBounds m) :
    regDualFeasibleSet S B = {y | IsRegDualFeasible S B y} := rfl

/-- Membership characterization for `regDualFeasibleSet`. -/
@[simp, grind =] lemma mem_regDualFeasibleSet_iff (S : SdpData n m) (B : DualBounds m)
    {y : Fin m → ℝ} :
    y ∈ regDualFeasibleSet S B ↔
      (S.C - ∑ i : Fin m, y i • S.A i).PosSemidef ∧
        ∀ i : Fin m, B.lb i ≤ y i ∧ y i ≤ B.ub i := .rfl

/-- Extended-real optimal value of the regularized primal program `(P_λ)`. -/
noncomputable def regPrimalOptVal (S : SdpData n m) (B : DualBounds m) : EReal :=
  sInf ((fun V ↦ (regPrimalObj S B V : EReal)) '' regPrimalFeasibleSet S)

/-- Definitional `sInf` formula for `regPrimalOptVal`. -/
lemma regPrimalOptVal_def (S : SdpData n m) (B : DualBounds m) :
    regPrimalOptVal S B =
      sInf ((fun V ↦ (regPrimalObj S B V : EReal)) '' regPrimalFeasibleSet S) := rfl

/-- Extended-real optimal value of the regularized dual program `(D_λ)`. -/
noncomputable def regDualOptVal (S : SdpData n m) (B : DualBounds m) : EReal :=
  sSup ((fun y ↦ (S.dualObj y : EReal)) '' regDualFeasibleSet S B)

/-- Definitional `sSup` formula for `regDualOptVal`. -/
lemma regDualOptVal_def (S : SdpData n m) (B : DualBounds m) :
    regDualOptVal S B = sSup ((fun y ↦ (S.dualObj y : EReal)) '' regDualFeasibleSet S B) := rfl

/-- Every feasible point of `(P_λ)` upper-bounds `regPrimalOptVal`. -/
theorem regPrimalOptVal_le_of_mem {S : SdpData n m} {B : DualBounds m} {V : RegPrimalVar n m}
    (hV : V ∈ regPrimalFeasibleSet S) :
    regPrimalOptVal S B ≤ (regPrimalObj S B V : EReal) :=
  sInf_le ⟨V, hV, rfl⟩

/-- Universal lower-bound characterization of `regPrimalOptVal`. -/
theorem le_regPrimalOptVal_iff {S : SdpData n m} {B : DualBounds m} {v : EReal} :
    v ≤ regPrimalOptVal S B ↔
      ∀ V ∈ regPrimalFeasibleSet S, v ≤ (regPrimalObj S B V : EReal) := by
  rw [regPrimalOptVal_def, le_sInf_iff, Set.forall_mem_image]

/-- Every feasible point of `(D_λ)` lower-bounds `regDualOptVal`. -/
theorem le_regDualOptVal_of_mem {S : SdpData n m} {B : DualBounds m} {y : Fin m → ℝ}
    (hy : y ∈ regDualFeasibleSet S B) :
    (S.dualObj y : EReal) ≤ regDualOptVal S B :=
  le_sSup ⟨y, hy, rfl⟩

/-- Universal upper-bound characterization of `regDualOptVal`. -/
theorem regDualOptVal_le_iff {S : SdpData n m} {B : DualBounds m} {v : EReal} :
    regDualOptVal S B ≤ v ↔
      ∀ y ∈ regDualFeasibleSet S B, (S.dualObj y : EReal) ≤ v := by
  rw [regDualOptVal_def, sSup_le_iff, Set.forall_mem_image]

/-- Optimality predicate for the regularized primal program `(P_λ)`. -/
def IsRegPrimalOptimal (S : SdpData n m) (B : DualBounds m) (V : RegPrimalVar n m) : Prop :=
  V ∈ regPrimalFeasibleSet S ∧
    ∀ V' ∈ regPrimalFeasibleSet S, regPrimalObj S B V ≤ regPrimalObj S B V'

/-- Definitional unfolding of `IsRegPrimalOptimal`. -/
lemma isRegPrimalOptimal_def (S : SdpData n m) (B : DualBounds m) (V : RegPrimalVar n m) :
    IsRegPrimalOptimal S B V =
      (V ∈ regPrimalFeasibleSet S ∧
        ∀ V' ∈ regPrimalFeasibleSet S, regPrimalObj S B V ≤ regPrimalObj S B V') := rfl

/-- Regularized primal optimality is equivalent to feasibility and attainment of `regPrimalOptVal`.
-/
theorem isRegPrimalOptimal_iff_regPrimalOptVal_eq {S : SdpData n m} {B : DualBounds m}
    {V : RegPrimalVar n m} :
    IsRegPrimalOptimal S B V ↔
      V ∈ regPrimalFeasibleSet S ∧ regPrimalOptVal S B = (regPrimalObj S B V : EReal) :=
  ⟨fun ⟨hV, hle⟩ ↦ ⟨hV, le_antisymm (regPrimalOptVal_le_of_mem hV)
    (le_regPrimalOptVal_iff.mpr fun _ hV' ↦ EReal.coe_le_coe_iff.mpr (hle _ hV'))⟩,
   fun ⟨hV, heq⟩ ↦ ⟨hV, fun _ hV' ↦ EReal.coe_le_coe_iff.mp
    (heq ▸ regPrimalOptVal_le_of_mem hV')⟩⟩

/-- Optimality predicate for the regularized dual program `(D_λ)`. -/
def IsRegDualOptimal (S : SdpData n m) (B : DualBounds m) (y : Fin m → ℝ) : Prop :=
  y ∈ regDualFeasibleSet S B ∧ ∀ y' ∈ regDualFeasibleSet S B, S.dualObj y' ≤ S.dualObj y

/-- Definitional unfolding of `IsRegDualOptimal`. -/
lemma isRegDualOptimal_def (S : SdpData n m) (B : DualBounds m) (y : Fin m → ℝ) :
    IsRegDualOptimal S B y =
      (y ∈ regDualFeasibleSet S B ∧ ∀ y' ∈ regDualFeasibleSet S B, S.dualObj y' ≤ S.dualObj y) :=
  rfl

/-- Regularized dual optimality is equivalent to feasibility and attainment of `regDualOptVal`. -/
theorem isRegDualOptimal_iff_regDualOptVal_eq {S : SdpData n m} {B : DualBounds m}
    {y : Fin m → ℝ} :
    IsRegDualOptimal S B y ↔
      y ∈ regDualFeasibleSet S B ∧ regDualOptVal S B = (S.dualObj y : EReal) :=
  ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, le_antisymm
    (regDualOptVal_le_iff.mpr fun _ hy' ↦ EReal.coe_le_coe_iff.mpr (hle _ hy'))
    (le_regDualOptVal_of_mem hy)⟩,
   fun ⟨hy, heq⟩ ↦ ⟨hy, fun _ hy' ↦ EReal.coe_le_coe_iff.mp
    (heq ▸ le_regDualOptVal_of_mem hy')⟩⟩

/-- Auxiliary right-hand side vector for `(RP'_λ)` and `(RD'_λ)`:
`b_i - (\langle A_i, X^* \rangle - \langle P A_i P^\top, P X^* P^\top \rangle)`. -/
def auxRhs (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (Xstar : Matrix (Fin n) (Fin n) ℝ) : Fin m → ℝ :=
  fun i ↦ S.b i - (frobeniusInner (S.A i) Xstar -
    frobeniusInner (congruenceMap P (S.A i)) (congruenceMap P Xstar))

/-- Definitional formula for `auxRhs`. -/
lemma auxRhs_def (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (Xstar : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) :
    auxRhs S P Xstar i = S.b i - (frobeniusInner (S.A i) Xstar -
      frobeniusInner (congruenceMap P (S.A i)) (congruenceMap P Xstar)) := rfl

/-- Algebraic cancellation showing that adding and subtracting `\bar{\lambda}_i^* -
\underline{\lambda}_i^*` inside the auxiliary RHS difference leaves `auxRhs` unchanged. -/
theorem auxRhs_eq_with_lam (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (Xstar : Matrix (Fin n) (Fin n) ℝ) (lamU lamL : ℝ) (i : Fin m) :
    S.b i - ((frobeniusInner (S.A i) Xstar + lamU - lamL) -
      (frobeniusInner (congruenceMap P (S.A i)) (congruenceMap P Xstar) + lamU - lamL)) =
      auxRhs S P Xstar i := by
  rw [auxRhs_def]; ring

/-- The auxiliary projected SDP data `(RP'_λ)` / `(RD'_λ)` constructed around `Xstar`. -/
def SdpData.auxProjected (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (Xstar : Matrix (Fin n) (Fin n) ℝ) : SdpData k m where
  C := congruenceMap P S.C
  A i := congruenceMap P (S.A i)
  b := auxRhs S P Xstar

/-- Definitional formula for `SdpData.auxProjected`. -/
lemma SdpData.auxProjected_def (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (Xstar : Matrix (Fin n) (Fin n) ℝ) :
    S.auxProjected P Xstar =
      ⟨congruenceMap P S.C, fun i ↦ congruenceMap P (S.A i), auxRhs S P Xstar⟩ := rfl

@[simp, grind =] lemma SdpData.auxProjected_C (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (Xstar : Matrix (Fin n) (Fin n) ℝ) :
    (S.auxProjected P Xstar).C = congruenceMap P S.C := rfl

@[simp, grind =] lemma SdpData.auxProjected_A (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (Xstar : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) :
    (S.auxProjected P Xstar).A i = congruenceMap P (S.A i) := rfl

@[simp, grind =] lemma SdpData.auxProjected_b (S : SdpData n m) (P : Matrix (Fin k) (Fin n) ℝ)
    (Xstar : Matrix (Fin n) (Fin n) ℝ) :
    (S.auxProjected P Xstar).b = auxRhs S P Xstar := rfl

end RegDefs

end RegularizedPrograms

/-! ### 4. Sparse Sub-Gaussian Random Projection Ensemble -/

section SparseSubgaussianEnsemble

/-- A random `k × n` matrix `P` follows the sparse sub-Gaussian projection law with sparsity
parameter `γ ∈ (0, 1)` if `0 < k`, `0 < γ < 1`, and `P_{ij} = B_{ij} G_{ij}` where the `2 k n`
entries `B_{ij} ~ Ber(1, 0, γ)` and `G_{ij} ~ \mathcal{N}(0, (k γ)^{-1})` are mutually
independent. -/
def IsSparseSubgaussianProjector {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k n : ℕ) (γ : ℝ) (P : Ω → Matrix (Fin k) (Fin n) ℝ) : Prop :=
  0 < k ∧ 0 < γ ∧ γ < 1 ∧
  ∃ (B G : Fin k → Fin n → Ω → ℝ) (q : unitInterval),
    (q : ℝ) = γ ∧
    (∀ i j ω, P ω i j = B i j ω * G i j ω) ∧
    iIndepFun (Sum.elim (Function.uncurry B) (Function.uncurry G)) μ ∧
    (∀ i j, HasLaw (B i j) Ber((1 : ℝ), 0, q) μ) ∧
    (∀ i j, HasLaw (G i j) (gaussianReal 0 (Real.toNNReal ((k : ℝ) * γ)⁻¹)) μ)

/-- Definitional unfolding of `IsSparseSubgaussianProjector`. -/
lemma isSparseSubgaussianProjector_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k n : ℕ) (γ : ℝ) (P : Ω → Matrix (Fin k) (Fin n) ℝ) :
    IsSparseSubgaussianProjector μ k n γ P =
      (0 < k ∧ 0 < γ ∧ γ < 1 ∧
      ∃ (B G : Fin k → Fin n → Ω → ℝ) (q : unitInterval),
        (q : ℝ) = γ ∧
        (∀ i j ω, P ω i j = B i j ω * G i j ω) ∧
        iIndepFun (Sum.elim (Function.uncurry B) (Function.uncurry G)) μ ∧
        (∀ i j, HasLaw (B i j) Ber((1 : ℝ), 0, q) μ) ∧
        (∀ i j, HasLaw (G i j) (gaussianReal 0 (Real.toNNReal ((k : ℝ) * γ)⁻¹)) μ)) := rfl

/-- Unnormalized isotropic sparse sub-Gaussian random matrix `Q` with `0 < k`, `0 < γ < 1`, and
independent `Q_{ij} = B_{ij} G_{ij}` where `B_{ij} ~ Ber(1, 0, γ)` and
`G_{ij} ~ \mathcal{N}(0, γ^{-1})`, so `(\sqrt{k})^{-1} Q` satisfies
`IsSparseSubgaussianProjector`. -/
def IsSparseSubgaussianIsotropicMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k n : ℕ) (γ : ℝ) (Q : Ω → Matrix (Fin k) (Fin n) ℝ) : Prop :=
  0 < k ∧ 0 < γ ∧ γ < 1 ∧
  ∃ (B G : Fin k → Fin n → Ω → ℝ) (q : unitInterval),
    (q : ℝ) = γ ∧
    (∀ i j ω, Q ω i j = B i j ω * G i j ω) ∧
    iIndepFun (Sum.elim (Function.uncurry B) (Function.uncurry G)) μ ∧
    (∀ i j, HasLaw (B i j) Ber((1 : ℝ), 0, q) μ) ∧
    (∀ i j, HasLaw (G i j) (gaussianReal 0 (Real.toNNReal γ⁻¹)) μ)

/-- Definitional unfolding of `IsSparseSubgaussianIsotropicMatrix`. -/
lemma isSparseSubgaussianIsotropicMatrix_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (k n : ℕ) (γ : ℝ) (Q : Ω → Matrix (Fin k) (Fin n) ℝ) :
    IsSparseSubgaussianIsotropicMatrix μ k n γ Q =
      (0 < k ∧ 0 < γ ∧ γ < 1 ∧
      ∃ (B G : Fin k → Fin n → Ω → ℝ) (q : unitInterval),
        (q : ℝ) = γ ∧
        (∀ i j ω, Q ω i j = B i j ω * G i j ω) ∧
        iIndepFun (Sum.elim (Function.uncurry B) (Function.uncurry G)) μ ∧
        (∀ i j, HasLaw (B i j) Ber((1 : ℝ), 0, q) μ) ∧
        (∀ i j, HasLaw (G i j) (gaussianReal 0 (Real.toNNReal γ⁻¹)) μ)) := rfl

/-- Rescaling an isotropic sparse sub-Gaussian matrix `Q` by `(\sqrt{k})^{-1}` yields a
normalized `IsSparseSubgaussianProjector`. -/
theorem IsSparseSubgaussianIsotropicMatrix.smul_inv_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {γ : ℝ} {Q : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hQ : IsSparseSubgaussianIsotropicMatrix μ k n γ Q) :
    IsSparseSubgaussianProjector μ k n γ (fun ω ↦ (√(k : ℝ))⁻¹ • Q ω) := by
  rcases hQ with ⟨hk, hγ0, hγ1, B, G, q, hq, hQeq, hindep, hB, hG⟩
  refine ⟨hk, hγ0, hγ1, B, (fun i j ω ↦ (√(k : ℝ))⁻¹ * G i j ω), q, hq, ?_, ?_, hB, ?_⟩
  · intro i j ω
    simp only [Matrix.smul_apply, smul_eq_mul, hQeq i j ω]
    ring
  · have hcomp : Sum.elim (Function.uncurry B)
          (Function.uncurry fun i j ω ↦ (√(k : ℝ))⁻¹ * G i j ω) =
        fun idx ↦ (Sum.elim (fun (_ : Fin k × Fin n) (x : ℝ) ↦ x)
          (fun (_ : Fin k × Fin n) (x : ℝ) ↦ (√(k : ℝ))⁻¹ * x) idx) ∘
          Sum.elim (Function.uncurry B) (Function.uncurry G) idx := by
      ext idx ω
      rcases idx with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
    rw [hcomp]
    refine hindep.comp
      (fun idx ↦ Sum.elim (fun (_ : Fin k × Fin n) (x : ℝ) ↦ x)
        (fun (_ : Fin k × Fin n) (x : ℝ) ↦ (√(k : ℝ))⁻¹ * x) idx) ?_
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact measurable_id
    · exact measurable_const.mul measurable_id
  · intro i j
    have hlaw := gaussianReal_const_mul (hG i j) (√(k : ℝ))⁻¹
    have hv : NNReal.mk ((√(k : ℝ))⁻¹ ^ 2) (sq_nonneg _) * Real.toNNReal γ⁻¹ =
        Real.toNNReal ((k : ℝ) * γ)⁻¹ := by
      apply NNReal.eq
      simp only [NNReal.coe_mul, NNReal.coe_mk, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg k), Real.coe_toNNReal _ (inv_nonneg.mpr hγ0.le),
        mul_inv_rev]
      rw [Real.coe_toNNReal _
        (mul_nonneg (inv_nonneg.mpr hγ0.le) (inv_nonneg.mpr (Nat.cast_nonneg k))), mul_comm]
    rw [mul_zero, hv] at hlaw
    exact hlaw

/-- Canonical product sample space for a `k × n` sparse sub-Gaussian random projection, indexed by
`(Fin k × Fin n) ⊕ (Fin k × Fin n)` for the Bernoulli indicators and Gaussian weights. -/
abbrev SparseSubgaussianSampleSpace (k n : ℕ) : Type :=
  (Fin k × Fin n) ⊕ (Fin k × Fin n) → ℝ

/-- Coordinate marginal measures for `sparseSubgaussianMeasure`: `Ber(1, 0, projIcc γ)` on `inl`
and `gaussianReal 0 (toNNReal ((k * γ)⁻¹))` on `inr`. -/
noncomputable def sparseSubgaussianCoordMeasure (k n : ℕ) (γ : ℝ) :
    (Fin k × Fin n) ⊕ (Fin k × Fin n) → Measure ℝ
  | Sum.inl _ => Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one γ)
  | Sum.inr _ => gaussianReal 0 ((Real.toNNReal ((k : ℝ) * γ)⁻¹))

/-- Every coordinate marginal of `sparseSubgaussianCoordMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_sparseSubgaussianCoordMeasure (k n : ℕ) (γ : ℝ)
    (idx : (Fin k × Fin n) ⊕ (Fin k × Fin n)) :
    IsProbabilityMeasure (sparseSubgaussianCoordMeasure k n γ idx) := by
  rcases idx with ⟨i, j⟩ | ⟨i, j⟩ <;> dsimp [sparseSubgaussianCoordMeasure] <;> infer_instance

/-- Canonical product probability measure on `SparseSubgaussianSampleSpace k n`. -/
noncomputable def sparseSubgaussianMeasure (k n : ℕ) (γ : ℝ) :
    Measure (SparseSubgaussianSampleSpace k n) :=
  Measure.pi (sparseSubgaussianCoordMeasure k n γ)

/-- Definitional unfolding of `sparseSubgaussianMeasure`. -/
lemma sparseSubgaussianMeasure_def (k n : ℕ) (γ : ℝ) :
    sparseSubgaussianMeasure k n γ = Measure.pi (sparseSubgaussianCoordMeasure k n γ) := rfl

/-- Canonical random projection matrix `ω ↦ (ω (inl (i, j)) * ω (inr (i, j)))` on
`SparseSubgaussianSampleSpace k n`. -/
def canonicalSparseProjector (k n : ℕ) (ω : SparseSubgaussianSampleSpace k n) :
    Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ω (Sum.inl (i, j)) * ω (Sum.inr (i, j))

/-- Definitional entry formula for `canonicalSparseProjector`. -/
@[simp, grind =] lemma canonicalSparseProjector_apply (k n : ℕ)
    (ω : SparseSubgaussianSampleSpace k n) (i : Fin k) (j : Fin n) :
    canonicalSparseProjector k n ω i j = ω (Sum.inl (i, j)) * ω (Sum.inr (i, j)) := rfl

/-- The canonical construction `(sparseSubgaussianMeasure k n γ, canonicalSparseProjector k n)`
unconditionally realizes `IsSparseSubgaussianProjector` for all `0 < k`, `0 < γ < 1`, and `n`. -/
theorem isSparseSubgaussianProjector_canonical {k n : ℕ} {γ : ℝ}
    (hk : 0 < k) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsSparseSubgaussianProjector (sparseSubgaussianMeasure k n γ) k n γ
      (canonicalSparseProjector k n) := by
  let q : unitInterval := Set.projIcc 0 1 zero_le_one γ
  have hq : (q : ℝ) = γ := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hγ0.le, hγ1.le⟩)
  refine ⟨hk, hγ0, hγ1, (fun i j ω ↦ ω (Sum.inl (i, j))), (fun i j ω ↦ ω (Sum.inr (i, j))),
    q, hq, fun i j ω ↦ rfl, ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hind := ProbabilityTheory.iIndepFun_pi
      (μ := sparseSubgaussianCoordMeasure k n γ) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id.aemeasurable)
    have heq : Sum.elim (Function.uncurry fun i j ω ↦ ω (Sum.inl (i, j)))
          (Function.uncurry fun i j ω ↦ ω (Sum.inr (i, j))) =
        fun idx (ω : SparseSubgaussianSampleSpace k n) ↦ ω idx := by
      ext (⟨i, j⟩ | ⟨i, j⟩) ω <;> rfl
    rw [heq]
    exact hind
  · exact (measurePreserving_eval (sparseSubgaussianCoordMeasure k n γ) (Sum.inl (i, j))).hasLaw
  · exact (measurePreserving_eval (sparseSubgaussianCoordMeasure k n γ) (Sum.inr (i, j))).hasLaw

end SparseSubgaussianEnsemble

end Papers.arxiv_2406_14249
