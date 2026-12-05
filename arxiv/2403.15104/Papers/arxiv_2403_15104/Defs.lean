module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Bekbaev, "On finite dimensional algebras
   with only trivial derivations(automorphisms) and simple algebras", arXiv:2403.15104,
   https://arxiv.org/abs/2403.15104. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15104/README.md.
-/

public import PaperLib.Algebra.AlgebraVariety.Basic
public import PaperLib.Algebra.AlgebraVariety.DerivationBound
public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.Ideal
public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import PaperLib.Algebra.TwoDimAlgebra.Ideals
public import TauCeti.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
public import Mathlib.Algebra.Lie.Submodule

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for `arXiv:2403.15104`

Definitions and foundational API for finite-dimensional algebras over a field having only trivial
derivations or trivial automorphisms, simple algebras, `k`-local derivations and automorphisms,
inductive block extensions, and two-dimensional matrix-of-structure-constants (MSC) canonical
representatives from U. Bekbaev (`arXiv:2403.15104`).
-/

public section

namespace Papers.arxiv_2403_15104

open AlgebraVariety

/-! ### 1. Trivial derivations, trivial automorphisms, simplicity, and `k`-local maps -/

section DerivationProps

section Defs
variable (R : Type*) (A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- An `R`-algebra `A` has only trivial derivations if every element of
`TauCeti.derivationLieAlgebra R A` is zero. -/
def HasTrivDer : Prop := ∀ D : TauCeti.derivationLieAlgebra R A, (D : Module.End R A) = 0

theorem hasTrivDer_def :
    HasTrivDer R A = (∀ D : TauCeti.derivationLieAlgebra R A, (D : Module.End R A) = 0) := (rfl)

/-- A (not necessarily linear) map `B : A → A` is a `k`-local derivation if on every `k`-tuple
of elements in `A` it agrees with some global derivation of `A`. -/
def IsKLocalDerivation (k : ℕ) (B : A → A) : Prop :=
  ∀ x : Fin k → A, ∃ D : TauCeti.derivationLieAlgebra R A,
    ∀ i, B (x i) = (D : Module.End R A) (x i)

theorem isKLocalDerivation_def (k : ℕ) (B : A → A) :
    IsKLocalDerivation R A k B =
      (∀ x : Fin k → A, ∃ D : TauCeti.derivationLieAlgebra R A,
        ∀ i, B (x i) = (D : Module.End R A) (x i)) := (rfl)

/-- Every `k`-local derivation agrees with global derivations iff `IsKLocalDerivation` forces
being the underlying function of an element of `TauCeti.derivationLieAlgebra R A`. -/
def LocalDerEqDer (k : ℕ) : Prop :=
  ∀ B : A → A, IsKLocalDerivation R A k B ↔
    ∃ D : TauCeti.derivationLieAlgebra R A, ∀ x, B x = (D : Module.End R A) x

theorem localDerEqDer_def (k : ℕ) :
    LocalDerEqDer R A k =
      (∀ B : A → A, IsKLocalDerivation R A k B ↔
        ∃ D : TauCeti.derivationLieAlgebra R A, ∀ x, B x = (D : Module.End R A) x) := (rfl)

end Defs

section SimpIff
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

@[simp] theorem hasTrivDer_iff :
    HasTrivDer R A ↔ ∀ D : TauCeti.derivationLieAlgebra R A, (D : Module.End R A) = 0 := Iff.rfl

@[simp] theorem isKLocalDerivation_iff {k : ℕ} {B : A → A} :
    IsKLocalDerivation R A k B ↔
      ∀ x : Fin k → A, ∃ D : TauCeti.derivationLieAlgebra R A,
        ∀ i, B (x i) = (D : Module.End R A) (x i) := Iff.rfl

@[simp] theorem localDerEqDer_iff {k : ℕ} :
    LocalDerEqDer R A k ↔
      ∀ B : A → A, IsKLocalDerivation R A k B ↔
        ∃ D : TauCeti.derivationLieAlgebra R A, ∀ x, B x = (D : Module.End R A) x := Iff.rfl

end SimpIff

end DerivationProps

section AutomorphismProps

section Defs
variable (R : Type*) (A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- An `R`-algebra `A` has only trivial automorphisms if every algebra automorphism is `1`. -/
def HasTrivAut : Prop := ∀ φ : A ≃ₙₐ[R] A, φ = 1

theorem hasTrivAut_def : HasTrivAut R A = (∀ φ : A ≃ₙₐ[R] A, φ = 1) := (rfl)

/-- A (not necessarily linear) map `B : A → A` is a `k`-local automorphism if on every `k`-tuple
of elements in `A` it agrees with some global automorphism of `A`. -/
def IsKLocalAutomorphism (k : ℕ) (B : A → A) : Prop :=
  ∀ x : Fin k → A, ∃ φ : A ≃ₙₐ[R] A, ∀ i, B (x i) = φ (x i)

theorem isKLocalAutomorphism_def (k : ℕ) (B : A → A) :
    IsKLocalAutomorphism R A k B =
      (∀ x : Fin k → A, ∃ φ : A ≃ₙₐ[R] A, ∀ i, B (x i) = φ (x i)) := (rfl)

/-- Every `k`-local automorphism agrees with global automorphisms iff `IsKLocalAutomorphism` forces
being the underlying function of an element of `A ≃ₙₐ[R] A`. -/
def LocalAutEqAut (k : ℕ) : Prop :=
  ∀ B : A → A, IsKLocalAutomorphism R A k B ↔ ∃ φ : A ≃ₙₐ[R] A, ∀ x, B x = φ x

theorem localAutEqAut_def (k : ℕ) :
    LocalAutEqAut R A k =
      (∀ B : A → A, IsKLocalAutomorphism R A k B ↔ ∃ φ : A ≃ₙₐ[R] A, ∀ x, B x = φ x) :=
  (rfl)

end Defs

section SimpIff
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

@[simp] theorem hasTrivAut_iff : HasTrivAut R A ↔ ∀ φ : A ≃ₙₐ[R] A, φ = 1 := Iff.rfl

@[simp] theorem isKLocalAutomorphism_iff {k : ℕ} {B : A → A} :
    IsKLocalAutomorphism R A k B ↔
      ∀ x : Fin k → A, ∃ φ : A ≃ₙₐ[R] A, ∀ i, B (x i) = φ (x i) := Iff.rfl

@[simp] theorem localAutEqAut_iff {k : ℕ} :
    LocalAutEqAut R A k ↔
      ∀ B : A → A, IsKLocalAutomorphism R A k B ↔ ∃ φ : A ≃ₙₐ[R] A, ∀ x, B x = φ x := Iff.rfl

end SimpIff

end AutomorphismProps

section Congruence

/-- Triviality of derivations is invariant under non-unital algebra isomorphism. -/
theorem hasTrivDer_congr {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (e : A ≃ₙₐ[R] B) :
    HasTrivDer R A ↔ HasTrivDer R B := by
  let L := derivationLieAlgebraEquivOfAlgEquiv e
  simp only [hasTrivDer_iff]
  refine ⟨fun h D ↦ ?_, fun h D ↦ ?_⟩
  · have h0 : L.symm D = 0 := Subtype.ext (h (L.symm D))
    have hD : D = 0 := by rw [← L.apply_symm_apply D, h0, map_zero]
    exact congrArg Subtype.val hD
  · have h0 : L D = 0 := Subtype.ext (h (L D))
    have hD : D = 0 := by rw [← L.symm_apply_apply D, h0, map_zero]
    exact congrArg Subtype.val hD

/-- Triviality of automorphisms is invariant under non-unital algebra isomorphism. -/
theorem hasTrivAut_congr {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [NonUnitalNonAssocSemiring B] [Module R B] (e : A ≃ₙₐ[R] B) :
    HasTrivAut R A ↔ HasTrivAut R B := by
  let G := NonUnitalAlgEquiv.autCongr e
  simp only [hasTrivAut_iff]
  exact ⟨fun h φ ↦ G.symm.injective (by simpa using h (G.symm φ)),
    fun h φ ↦ G.injective (by simpa using h (G φ))⟩

end Congruence

/-! ### 2. Subsets of `AlgStruct` and MSC block matrices -/

section VarietySubsets

section Defs
variable (R : Type*) [CommRing R] (n : ℕ)

/-- `𝒜_{n, triv.der}`: structure constant tensors having only trivial derivations. -/
def trivDerSet : Set (AlgStruct R n) := {c | HasTrivDer R c.Alg}

theorem trivDerSet_def : trivDerSet R n = {c | HasTrivDer R c.Alg} := (rfl)

/-- `𝒜_{n, triv.aut}`: structure constant tensors having only trivial automorphisms. -/
def trivAutSet : Set (AlgStruct R n) := {c | HasTrivAut R c.Alg}

theorem trivAutSet_def : trivAutSet R n = {c | HasTrivAut R c.Alg} := (rfl)

/-- Simple `n`-dimensional algebras in `AlgStruct R n`. -/
def simpleSet : Set (AlgStruct R n) := {c | NonAssocAlgebra.IsSimple R c.Alg}

theorem simpleSet_def : simpleSet R n = {c | NonAssocAlgebra.IsSimple R c.Alg} := (rfl)

/-- Orbit saturation `{g · A | A ∈ S, g ∈ GL_n(R)}` of a subset `S ⊆ AlgStruct R n`. -/
def orbitClosureGL (S : Set (AlgStruct R n)) : Set (AlgStruct R n) :=
  {b | ∃ a ∈ S, ∃ g : Matrix.GeneralLinearGroup (Fin n) R, conjAction g a = b}

theorem orbitClosureGL_def (S : Set (AlgStruct R n)) :
    orbitClosureGL R n S =
      {b | ∃ a ∈ S, ∃ g : Matrix.GeneralLinearGroup (Fin n) R, conjAction g a = b} := (rfl)

end Defs

section SimpIff
variable {R : Type*} [CommRing R] {n : ℕ}

@[simp] theorem mem_trivDerSet_iff {c : AlgStruct R n} :
    c ∈ trivDerSet R n ↔ HasTrivDer R c.Alg := Iff.rfl

@[simp] theorem mem_trivAutSet_iff {c : AlgStruct R n} :
    c ∈ trivAutSet R n ↔ HasTrivAut R c.Alg := Iff.rfl

@[simp] theorem mem_simpleSet_iff {c : AlgStruct R n} :
    c ∈ simpleSet R n ↔ NonAssocAlgebra.IsSimple R c.Alg := Iff.rfl

@[simp] theorem mem_orbitClosureGL_iff {S : Set (AlgStruct R n)} {b : AlgStruct R n} :
    b ∈ orbitClosureGL R n S ↔
      ∃ a ∈ S, ∃ g : Matrix.GeneralLinearGroup (Fin n) R, conjAction g a = b := Iff.rfl

end SimpIff

end VarietySubsets

section BlockMatrices

/-- Left multiplication matrix `A_i` of `c : AlgStruct R n`, with `(k, j)`-entry `c (i, j, k)`. -/
def leftMulMat {R : Type*} {n : ℕ} (c : AlgStruct R n) (i : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k j ↦ c (i, j, k)

@[simp] theorem leftMulMat_apply {R : Type*} {n : ℕ} (c : AlgStruct R n) (i k j : Fin n) :
    leftMulMat c i k j = c (i, j, k) := (rfl)

/-- Right multiplication matrix `A^o_i` of `c : AlgStruct R n`, with `(k, j)`-entry
`c (j, i, k)`. -/
def rightMulMat {R : Type*} {n : ℕ} (c : AlgStruct R n) (i : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k j ↦ c (j, i, k)

@[simp] theorem rightMulMat_apply {R : Type*} {n : ℕ} (c : AlgStruct R n) (i k j : Fin n) :
    rightMulMat c i k j = c (j, i, k) := (rfl)

/-- Trace `tr(A_i) = ∑ r, c (i, r, r)` of the `i`-th left-multiplication matrix. -/
def leftMulTrace {R : Type*} [AddCommMonoid R] {n : ℕ} (c : AlgStruct R n) (i : Fin n) : R :=
  (leftMulMat c i).trace

theorem leftMulTrace_def {R : Type*} [AddCommMonoid R] {n : ℕ} (c : AlgStruct R n) (i : Fin n) :
    leftMulTrace c i = (leftMulMat c i).trace := (rfl)

@[simp] theorem leftMulTrace_eq_sum {R : Type*} [AddCommMonoid R] {n : ℕ}
    (c : AlgStruct R n) (i : Fin n) :
    leftMulTrace c i = ∑ r : Fin n, c (i, r, r) := (rfl)

/-- Block-column matrix `A'_{bl}` with blocks `A'_i + tr(A'_i) I` for `i : Fin m`. -/
def blockColTraceShift {R : Type*} [CommRing R] {m : ℕ} (c' : AlgStruct R m) :
    Matrix (Fin m × Fin m) (Fin m) R :=
  Matrix.of fun ik j ↦ leftMulMat c' ik.1 ik.2 j +
    (if ik.2 = j then leftMulTrace c' ik.1 else 0)

@[simp] theorem blockColTraceShift_apply {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (i k j : Fin m) :
    blockColTraceShift c' (i, k) j =
      c' (i, j, k) + (if k = j then leftMulTrace c' i else 0) := (rfl)

/-- Augmented block-column matrix `A''_{bl}` with blocks `(colVec i | A'_i + tr(A'_i) I)`. -/
def blockColTraceShiftAug {R : Type*} [CommRing R] {m : ℕ} (c' : AlgStruct R m)
    (colVec : Fin m → Fin m → R) : Matrix (Fin m × Fin m) (Fin (m + 1)) R :=
  Matrix.of fun ik j ↦ Fin.cases (colVec ik.1 ik.2) (blockColTraceShift c' ik) j

@[simp] theorem blockColTraceShiftAug_zero {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (colVec : Fin m → Fin m → R) (i k : Fin m) :
    blockColTraceShiftAug c' colVec (i, k) 0 = colVec i k := (rfl)

@[simp] theorem blockColTraceShiftAug_succ {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (colVec : Fin m → Fin m → R) (i k j : Fin m) :
    blockColTraceShiftAug c' colVec (i, k) j.succ = blockColTraceShift c' (i, k) j := (rfl)

/-- Inductive `(m + 1)`-dimensional extension `A` built from `A₁ : Mat((m+1)×(m+1))`, column
vectors `colVec i : Fin m → R`, and `c' : AlgStruct R m` via Theorems 3.2, 4.1, and 5.1. -/
def extendStructMatrix {R : Type*} [CommRing R] {m : ℕ} (c' : AlgStruct R m)
    (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (colVec : Fin m → Fin m → R) :
    AlgStruct R (m + 1) :=
  fun ⟨i, j, k⟩ ↦
    Fin.cases (A₁ k j)
      (fun i' ↦ Fin.cases
        (Fin.cases (-leftMulTrace c' i') (fun k' ↦ colVec i' k') k)
        (fun j' ↦ Fin.cases 0 (fun k' ↦ c' (i', j', k')) k)
        j)
      i

@[simp] theorem extendStructMatrix_zero {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) (j k : Fin (m + 1)) :
    extendStructMatrix c' A₁ colVec (0, j, k) = A₁ k j := (rfl)

@[simp] theorem extendStructMatrix_succ_zero_zero {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) (i' : Fin m) :
    extendStructMatrix c' A₁ colVec (i'.succ, 0, 0) = -leftMulTrace c' i' := (rfl)

@[simp] theorem extendStructMatrix_succ_zero_succ {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) (i' k' : Fin m) :
    extendStructMatrix c' A₁ colVec (i'.succ, 0, k'.succ) = colVec i' k' := (rfl)

@[simp] theorem extendStructMatrix_succ_succ_zero {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) (i' j' : Fin m) :
    extendStructMatrix c' A₁ colVec (i'.succ, j'.succ, 0) = 0 := (rfl)

@[simp] theorem extendStructMatrix_succ_succ_succ {R : Type*} [CommRing R] {m : ℕ}
    (c' : AlgStruct R m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (colVec : Fin m → Fin m → R) (i' j' k' : Fin m) :
    extendStructMatrix c' A₁ colVec (i'.succ, j'.succ, k'.succ) = c' (i', j', k') := (rfl)

end BlockMatrices

/-! ### 3. Two-dimensional MSC bridge and paper `A₁`–`A₁₂` representatives -/

section TwoDimBridge

/-- Convert a `TwoDimAlgebra.StructMatrix R` to `AlgebraVariety.AlgStruct R 2`. -/
def structMatrixToAlgStruct {R : Type*} (M : TwoDimAlgebra.StructMatrix R) : AlgStruct R 2 :=
  fun ⟨i, j, k⟩ ↦
    match i, j, k with
    | 0, 0, 0 => M.α₁ | 0, 1, 0 => M.α₂ | 1, 0, 0 => M.α₃ | 1, 1, 0 => M.α₄
    | 0, 0, 1 => M.β₁ | 0, 1, 1 => M.β₂ | 1, 0, 1 => M.β₃ | 1, 1, 1 => M.β₄

@[simp] theorem structMatrixToAlgStruct_000 {R : Type*} (M : TwoDimAlgebra.StructMatrix R) :
    structMatrixToAlgStruct M (0, 0, 0) = M.α₁ := (rfl)
@[simp] theorem structMatrixToAlgStruct_010 {R : Type*} (M : TwoDimAlgebra.StructMatrix R) :
    structMatrixToAlgStruct M (0, 1, 0) = M.α₂ := (rfl)
@[simp] theorem structMatrixToAlgStruct_100 {R : Type*} (M : TwoDimAlgebra.StructMatrix R) :
    structMatrixToAlgStruct M (1, 0, 0) = M.α₃ := (rfl)
@[simp] theorem structMatrixToAlgStruct_110 {R : Type*} (M : TwoDimAlgebra.StructMatrix R) :
    structMatrixToAlgStruct M (1, 1, 0) = M.α₄ := (rfl)
@[simp] theorem structMatrixToAlgStruct_001 {R : Type*} (M : TwoDimAlgebra.StructMatrix R) :
    structMatrixToAlgStruct M (0, 0, 1) = M.β₁ := (rfl)
@[simp] theorem structMatrixToAlgStruct_011 {R : Type*} (M : TwoDimAlgebra.StructMatrix R) :
    structMatrixToAlgStruct M (0, 1, 1) = M.β₂ := (rfl)
@[simp] theorem structMatrixToAlgStruct_101 {R : Type*} (M : TwoDimAlgebra.StructMatrix R) :
    structMatrixToAlgStruct M (1, 0, 1) = M.β₃ := (rfl)
@[simp] theorem structMatrixToAlgStruct_111 {R : Type*} (M : TwoDimAlgebra.StructMatrix R) :
    structMatrixToAlgStruct M (1, 1, 1) = M.β₄ := (rfl)

/-- Convert `c : AlgStruct R 2` to `TwoDimAlgebra.StructMatrix R`. -/
def algStructToStructMatrix {R : Type*} (c : AlgStruct R 2) : TwoDimAlgebra.StructMatrix R :=
  ⟨c (0, 0, 0), c (0, 1, 0), c (1, 0, 0), c (1, 1, 0),
   c (0, 0, 1), c (0, 1, 1), c (1, 0, 1), c (1, 1, 1)⟩

@[simp] theorem algStructToStructMatrix_α₁ {R : Type*} (c : AlgStruct R 2) :
    (algStructToStructMatrix c).α₁ = c (0, 0, 0) := (rfl)
@[simp] theorem algStructToStructMatrix_α₂ {R : Type*} (c : AlgStruct R 2) :
    (algStructToStructMatrix c).α₂ = c (0, 1, 0) := (rfl)
@[simp] theorem algStructToStructMatrix_α₃ {R : Type*} (c : AlgStruct R 2) :
    (algStructToStructMatrix c).α₃ = c (1, 0, 0) := (rfl)
@[simp] theorem algStructToStructMatrix_α₄ {R : Type*} (c : AlgStruct R 2) :
    (algStructToStructMatrix c).α₄ = c (1, 1, 0) := (rfl)
@[simp] theorem algStructToStructMatrix_β₁ {R : Type*} (c : AlgStruct R 2) :
    (algStructToStructMatrix c).β₁ = c (0, 0, 1) := (rfl)
@[simp] theorem algStructToStructMatrix_β₂ {R : Type*} (c : AlgStruct R 2) :
    (algStructToStructMatrix c).β₂ = c (0, 1, 1) := (rfl)
@[simp] theorem algStructToStructMatrix_β₃ {R : Type*} (c : AlgStruct R 2) :
    (algStructToStructMatrix c).β₃ = c (1, 0, 1) := (rfl)
@[simp] theorem algStructToStructMatrix_β₄ {R : Type*} (c : AlgStruct R 2) :
    (algStructToStructMatrix c).β₄ = c (1, 1, 1) := (rfl)

@[simp] theorem algStructToStructMatrix_structMatrixToAlgStruct
    {R : Type*} (M : TwoDimAlgebra.StructMatrix R) :
    algStructToStructMatrix (structMatrixToAlgStruct M) = M := by
  ext <;> exact (rfl)

@[simp] theorem structMatrixToAlgStruct_algStructToStructMatrix
    {R : Type*} (c : AlgStruct R 2) :
    structMatrixToAlgStruct (algStructToStructMatrix c) = c := by
  funext ⟨i, j, k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> exact (rfl)

/-- Canonical `R`-algebra isomorphism `(structMatrixToAlgStruct M).Alg ≃ₙₐ[R] M.Alg`. -/
def structMatrixAlgEquiv {R : Type*} [CommRing R] (M : TwoDimAlgebra.StructMatrix R) :
    (structMatrixToAlgStruct M).Alg ≃ₙₐ[R] M.Alg where
  toFun x := M.mkVec (x.val 0) (x.val 1)
  invFun u := LinearMap.toBilinAlg (structMatrixToAlgStruct M).toBilinMap ![u.fst, u.snd]
  left_inv x := by
    ext i; fin_cases i <;> simp
  right_inv u := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp
  map_smul' r x := by
    ext <;> simp
  map_mul' x y := by
    ext <;>
    · simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply,
        Fin.sum_univ_two, structMatrixToAlgStruct_000, structMatrixToAlgStruct_010,
        structMatrixToAlgStruct_100, structMatrixToAlgStruct_110,
        structMatrixToAlgStruct_001, structMatrixToAlgStruct_011,
        structMatrixToAlgStruct_101, structMatrixToAlgStruct_111,
        TwoDimAlgebra.StructMatrix.mkVec_fst, TwoDimAlgebra.StructMatrix.mkVec_snd,
        TwoDimAlgebra.StructMatrix.mul_fst, TwoDimAlgebra.StructMatrix.mul_snd]
      ring

@[simp] theorem structMatrixAlgEquiv_apply {R : Type*} [CommRing R]
    (M : TwoDimAlgebra.StructMatrix R) (x : (structMatrixToAlgStruct M).Alg) :
    structMatrixAlgEquiv M x = M.mkVec (x.val 0) (x.val 1) := (rfl)

@[simp] theorem structMatrixAlgEquiv_symm_apply {R : Type*} [CommRing R]
    (M : TwoDimAlgebra.StructMatrix R) (u : M.Alg) :
    (structMatrixAlgEquiv M).symm u =
      LinearMap.toBilinAlg (structMatrixToAlgStruct M).toBilinMap ![u.fst, u.snd] := (rfl)

theorem leftMulTrace_structMatrixToAlgStruct_zero {R : Type*} [CommRing R]
    (M : TwoDimAlgebra.StructMatrix R) :
    leftMulTrace (structMatrixToAlgStruct M) 0 = M.leftTrace₁ := by
  simp [leftMulTrace_eq_sum, Fin.sum_univ_two, TwoDimAlgebra.StructMatrix.leftTrace₁_def]

theorem leftMulTrace_structMatrixToAlgStruct_one {R : Type*} [CommRing R]
    (M : TwoDimAlgebra.StructMatrix R) :
    leftMulTrace (structMatrixToAlgStruct M) 1 = M.leftTrace₂ := by
  simp [leftMulTrace_eq_sum, Fin.sum_univ_two, TwoDimAlgebra.StructMatrix.leftTrace₂_def]

section PaperRepresentatives

variable {R : Type*} [CommRing R]

/-- Representative `A₁(α₁, α₂, α₄, β₁)` of the full-rank trace family. -/
def mscPaperA1 (α₁ α₂ α₄ β₁ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, α₂, 1 + α₂, α₄, β₁, -α₁, 1 - α₁, -α₂⟩
/-- Representative `A₂(α₁, α₄, β₂)` of the rank-`1` right-trace family. -/
def mscPaperA2 (α₁ α₄ β₂ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, 0, 0, α₄, 1, β₂, 1 - α₁, 0⟩
/-- Representative `A₃(α₁, α₄, β₂)` of the rank-`1` right-trace family with `β₁ = 0`. -/
def mscPaperA3 (α₁ α₄ β₂ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩
/-- Representative `A₄(β₁, β₂)` of the rank-`1` right-trace symmetric-off-diagonal family. -/
def mscPaperA4 (β₁ β₂ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨0, 1, 1, 0, β₁, β₂, 1, -1⟩
/-- Representative `A₆(α₁, α₄)` of the rank-`1` left-trace family. -/
def mscPaperA6 (α₁ α₄ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, 0, 0, α₄, 1, 1 - α₁, -α₁, 0⟩
/-- Representative `A₇(α₁, α₄)` of the rank-`1` left-trace family with `β₁ = 0`. -/
def mscPaperA7 (α₁ α₄ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, 0, 0, α₄, 0, 1 - α₁, -α₁, 0⟩
/-- Representative `A₈(β₁)` of the rank-`1` left-trace symmetric-off-diagonal family. -/
def mscPaperA8 (β₁ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨0, 1, 1, 0, β₁, 1, 0, -1⟩
/-- Traceless commutative representative `A₁₀(β₁)` (also `A₉,₃` in characteristic `3`). -/
def mscPaperA10 (β₁ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨0, 1, 1, 1, β₁, 0, 0, -1⟩
/-- Traceless commutative representative `A₁₁(β₁)` (also `A₁₀,₃` in characteristic `3`). -/
def mscPaperA11 (β₁ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩
/-- Traceless commutative representative `A₁₂(β₁)` (also `A₁₁,₃` in characteristic `3`). -/
def mscPaperA12 (β₁ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨0, 1, 1, 0, β₁, 0, 0, -1⟩

/-- Characteristic-`2` full-rank trace representative `A₁,₂(α₁, α₂, α₄, β₁)`. -/
def mscPaperA1Char2 (α₁ α₂ α₄ β₁ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, α₂, α₂ + 1, α₄, β₁, α₁, 1 + α₁, α₂⟩
/-- Characteristic-`2` rank-`1` right-trace representative `A₂,₂(α₁, α₄, β₂)`. -/
def mscPaperA2Char2 (α₁ α₄ β₂ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, 0, 0, α₄, 1, β₂, 1 + α₁, 0⟩
/-- Characteristic-`2` rank-`1` right-trace representative `A₃,₂(α₁, α₄, β₂)`. -/
def mscPaperA3Char2 (α₁ α₄ β₂ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, 0, 0, α₄, 0, β₂, 1 + α₁, 0⟩
/-- Characteristic-`2` rank-`1` right-trace representative `A₄,₂(α₁, β₁, β₂)`. -/
def mscPaperA4Char2 (α₁ β₁ β₂ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, 1, 1, 0, β₁, β₂, 1 + α₁, 1⟩
/-- Characteristic-`2` rank-`1` left-trace representative `A₅,₂(α₁, α₄)`. -/
def mscPaperA5Char2 (α₁ α₄ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, 0, 0, α₄, 1, 1 + α₁, α₁, 0⟩
/-- Characteristic-`2` rank-`1` left-trace representative `A₆,₂(α₁, α₄)`. -/
def mscPaperA6Char2 (α₁ α₄ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, 0, 0, α₄, 0, 1 + α₁, α₁, 0⟩
/-- Characteristic-`2` rank-`1` left-trace representative `A₇,₂(α₁, β₁)`. -/
def mscPaperA7Char2 (α₁ β₁ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨α₁, 1, 1, 0, β₁, 1 + α₁, α₁, 1⟩
/-- Characteristic-`2` traceless representative `A₈,₂(β₁)`. -/
def mscPaperA8Char2 (β₁ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨0, 1, 1, 1, β₁, 0, 0, 1⟩
/-- Characteristic-`2` traceless representative `A₉,₂(β₁)`. -/
def mscPaperA9Char2 (β₁ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩
/-- Characteristic-`2` traceless representative `A₁₀,₂(β₁)`. -/
def mscPaperA10Char2 (β₁ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨1, 1, 1, 0, β₁, 1, 1, 1⟩
/-- Characteristic-`2` traceless representative `A₁₁,₂(β₁)`. -/
def mscPaperA11Char2 (β₁ : R) : TwoDimAlgebra.StructMatrix R :=
  ⟨0, 1, 1, 0, β₁, 0, 0, 1⟩

@[simp] theorem mscPaperA1_entries (α₁ α₂ α₄ β₁ : R) :
    (mscPaperA1 α₁ α₂ α₄ β₁).α₁ = α₁ ∧ (mscPaperA1 α₁ α₂ α₄ β₁).α₂ = α₂ ∧
    (mscPaperA1 α₁ α₂ α₄ β₁).α₃ = 1 + α₂ ∧ (mscPaperA1 α₁ α₂ α₄ β₁).α₄ = α₄ ∧
    (mscPaperA1 α₁ α₂ α₄ β₁).β₁ = β₁ ∧ (mscPaperA1 α₁ α₂ α₄ β₁).β₂ = -α₁ ∧
    (mscPaperA1 α₁ α₂ α₄ β₁).β₃ = 1 - α₁ ∧ (mscPaperA1 α₁ α₂ α₄ β₁).β₄ = -α₂ := by
  unfold mscPaperA1; simp

@[simp] theorem mscPaperA2_entries (α₁ α₄ β₂ : R) :
    (mscPaperA2 α₁ α₄ β₂).α₁ = α₁ ∧ (mscPaperA2 α₁ α₄ β₂).α₂ = 0 ∧
    (mscPaperA2 α₁ α₄ β₂).α₃ = 0 ∧ (mscPaperA2 α₁ α₄ β₂).α₄ = α₄ ∧
    (mscPaperA2 α₁ α₄ β₂).β₁ = 1 ∧ (mscPaperA2 α₁ α₄ β₂).β₂ = β₂ ∧
    (mscPaperA2 α₁ α₄ β₂).β₃ = 1 - α₁ ∧ (mscPaperA2 α₁ α₄ β₂).β₄ = 0 := by
  unfold mscPaperA2; simp

@[simp] theorem mscPaperA3_entries (α₁ α₄ β₂ : R) :
    (mscPaperA3 α₁ α₄ β₂).α₁ = α₁ ∧ (mscPaperA3 α₁ α₄ β₂).α₂ = 0 ∧
    (mscPaperA3 α₁ α₄ β₂).α₃ = 0 ∧ (mscPaperA3 α₁ α₄ β₂).α₄ = α₄ ∧
    (mscPaperA3 α₁ α₄ β₂).β₁ = 0 ∧ (mscPaperA3 α₁ α₄ β₂).β₂ = β₂ ∧
    (mscPaperA3 α₁ α₄ β₂).β₃ = 1 - α₁ ∧ (mscPaperA3 α₁ α₄ β₂).β₄ = 0 := by
  unfold mscPaperA3; simp

@[simp] theorem mscPaperA4_entries (β₁ β₂ : R) :
    (mscPaperA4 β₁ β₂).α₁ = 0 ∧ (mscPaperA4 β₁ β₂).α₂ = 1 ∧
    (mscPaperA4 β₁ β₂).α₃ = 1 ∧ (mscPaperA4 β₁ β₂).α₄ = 0 ∧
    (mscPaperA4 β₁ β₂).β₁ = β₁ ∧ (mscPaperA4 β₁ β₂).β₂ = β₂ ∧
    (mscPaperA4 β₁ β₂).β₃ = 1 ∧ (mscPaperA4 β₁ β₂).β₄ = -1 := by
  unfold mscPaperA4; simp

@[simp] theorem mscPaperA6_entries (α₁ α₄ : R) :
    (mscPaperA6 α₁ α₄).α₁ = α₁ ∧ (mscPaperA6 α₁ α₄).α₂ = 0 ∧
    (mscPaperA6 α₁ α₄).α₃ = 0 ∧ (mscPaperA6 α₁ α₄).α₄ = α₄ ∧
    (mscPaperA6 α₁ α₄).β₁ = 1 ∧ (mscPaperA6 α₁ α₄).β₂ = 1 - α₁ ∧
    (mscPaperA6 α₁ α₄).β₃ = -α₁ ∧ (mscPaperA6 α₁ α₄).β₄ = 0 := by
  unfold mscPaperA6; simp

@[simp] theorem mscPaperA7_entries (α₁ α₄ : R) :
    (mscPaperA7 α₁ α₄).α₁ = α₁ ∧ (mscPaperA7 α₁ α₄).α₂ = 0 ∧
    (mscPaperA7 α₁ α₄).α₃ = 0 ∧ (mscPaperA7 α₁ α₄).α₄ = α₄ ∧
    (mscPaperA7 α₁ α₄).β₁ = 0 ∧ (mscPaperA7 α₁ α₄).β₂ = 1 - α₁ ∧
    (mscPaperA7 α₁ α₄).β₃ = -α₁ ∧ (mscPaperA7 α₁ α₄).β₄ = 0 := by
  unfold mscPaperA7; simp

@[simp] theorem mscPaperA8_entries (β₁ : R) :
    (mscPaperA8 β₁).α₁ = 0 ∧ (mscPaperA8 β₁).α₂ = 1 ∧
    (mscPaperA8 β₁).α₃ = 1 ∧ (mscPaperA8 β₁).α₄ = 0 ∧
    (mscPaperA8 β₁).β₁ = β₁ ∧ (mscPaperA8 β₁).β₂ = 1 ∧
    (mscPaperA8 β₁).β₃ = 0 ∧ (mscPaperA8 β₁).β₄ = -1 := by
  unfold mscPaperA8; simp

@[simp] theorem mscPaperA10_entries (β₁ : R) :
    (mscPaperA10 β₁).α₁ = 0 ∧ (mscPaperA10 β₁).α₂ = 1 ∧
    (mscPaperA10 β₁).α₃ = 1 ∧ (mscPaperA10 β₁).α₄ = 1 ∧
    (mscPaperA10 β₁).β₁ = β₁ ∧ (mscPaperA10 β₁).β₂ = 0 ∧
    (mscPaperA10 β₁).β₃ = 0 ∧ (mscPaperA10 β₁).β₄ = -1 := by
  unfold mscPaperA10; simp

@[simp] theorem mscPaperA11_entries (β₁ : R) :
    (mscPaperA11 β₁).α₁ = 0 ∧ (mscPaperA11 β₁).α₂ = 0 ∧
    (mscPaperA11 β₁).α₃ = 0 ∧ (mscPaperA11 β₁).α₄ = 1 ∧
    (mscPaperA11 β₁).β₁ = β₁ ∧ (mscPaperA11 β₁).β₂ = 0 ∧
    (mscPaperA11 β₁).β₃ = 0 ∧ (mscPaperA11 β₁).β₄ = 0 := by
  unfold mscPaperA11; simp

@[simp] theorem mscPaperA12_entries (β₁ : R) :
    (mscPaperA12 β₁).α₁ = 0 ∧ (mscPaperA12 β₁).α₂ = 1 ∧
    (mscPaperA12 β₁).α₃ = 1 ∧ (mscPaperA12 β₁).α₄ = 0 ∧
    (mscPaperA12 β₁).β₁ = β₁ ∧ (mscPaperA12 β₁).β₂ = 0 ∧
    (mscPaperA12 β₁).β₃ = 0 ∧ (mscPaperA12 β₁).β₄ = -1 := by
  unfold mscPaperA12; simp

@[simp] theorem mscPaperA1Char2_entries (α₁ α₂ α₄ β₁ : R) :
    (mscPaperA1Char2 α₁ α₂ α₄ β₁).α₁ = α₁ ∧ (mscPaperA1Char2 α₁ α₂ α₄ β₁).α₂ = α₂ ∧
    (mscPaperA1Char2 α₁ α₂ α₄ β₁).α₃ = α₂ + 1 ∧ (mscPaperA1Char2 α₁ α₂ α₄ β₁).α₄ = α₄ ∧
    (mscPaperA1Char2 α₁ α₂ α₄ β₁).β₁ = β₁ ∧ (mscPaperA1Char2 α₁ α₂ α₄ β₁).β₂ = α₁ ∧
    (mscPaperA1Char2 α₁ α₂ α₄ β₁).β₃ = 1 + α₁ ∧ (mscPaperA1Char2 α₁ α₂ α₄ β₁).β₄ = α₂ := by
  unfold mscPaperA1Char2; simp

@[simp] theorem mscPaperA2Char2_entries (α₁ α₄ β₂ : R) :
    (mscPaperA2Char2 α₁ α₄ β₂).α₁ = α₁ ∧ (mscPaperA2Char2 α₁ α₄ β₂).α₂ = 0 ∧
    (mscPaperA2Char2 α₁ α₄ β₂).α₃ = 0 ∧ (mscPaperA2Char2 α₁ α₄ β₂).α₄ = α₄ ∧
    (mscPaperA2Char2 α₁ α₄ β₂).β₁ = 1 ∧ (mscPaperA2Char2 α₁ α₄ β₂).β₂ = β₂ ∧
    (mscPaperA2Char2 α₁ α₄ β₂).β₃ = 1 + α₁ ∧ (mscPaperA2Char2 α₁ α₄ β₂).β₄ = 0 := by
  unfold mscPaperA2Char2; simp

@[simp] theorem mscPaperA3Char2_entries (α₁ α₄ β₂ : R) :
    (mscPaperA3Char2 α₁ α₄ β₂).α₁ = α₁ ∧ (mscPaperA3Char2 α₁ α₄ β₂).α₂ = 0 ∧
    (mscPaperA3Char2 α₁ α₄ β₂).α₃ = 0 ∧ (mscPaperA3Char2 α₁ α₄ β₂).α₄ = α₄ ∧
    (mscPaperA3Char2 α₁ α₄ β₂).β₁ = 0 ∧ (mscPaperA3Char2 α₁ α₄ β₂).β₂ = β₂ ∧
    (mscPaperA3Char2 α₁ α₄ β₂).β₃ = 1 + α₁ ∧ (mscPaperA3Char2 α₁ α₄ β₂).β₄ = 0 := by
  unfold mscPaperA3Char2; simp

@[simp] theorem mscPaperA4Char2_entries (α₁ β₁ β₂ : R) :
    (mscPaperA4Char2 α₁ β₁ β₂).α₁ = α₁ ∧ (mscPaperA4Char2 α₁ β₁ β₂).α₂ = 1 ∧
    (mscPaperA4Char2 α₁ β₁ β₂).α₃ = 1 ∧ (mscPaperA4Char2 α₁ β₁ β₂).α₄ = 0 ∧
    (mscPaperA4Char2 α₁ β₁ β₂).β₁ = β₁ ∧ (mscPaperA4Char2 α₁ β₁ β₂).β₂ = β₂ ∧
    (mscPaperA4Char2 α₁ β₁ β₂).β₃ = 1 + α₁ ∧ (mscPaperA4Char2 α₁ β₁ β₂).β₄ = 1 := by
  unfold mscPaperA4Char2; simp

@[simp] theorem mscPaperA5Char2_entries (α₁ α₄ : R) :
    (mscPaperA5Char2 α₁ α₄).α₁ = α₁ ∧ (mscPaperA5Char2 α₁ α₄).α₂ = 0 ∧
    (mscPaperA5Char2 α₁ α₄).α₃ = 0 ∧ (mscPaperA5Char2 α₁ α₄).α₄ = α₄ ∧
    (mscPaperA5Char2 α₁ α₄).β₁ = 1 ∧ (mscPaperA5Char2 α₁ α₄).β₂ = 1 + α₁ ∧
    (mscPaperA5Char2 α₁ α₄).β₃ = α₁ ∧ (mscPaperA5Char2 α₁ α₄).β₄ = 0 := by
  unfold mscPaperA5Char2; simp

@[simp] theorem mscPaperA6Char2_entries (α₁ α₄ : R) :
    (mscPaperA6Char2 α₁ α₄).α₁ = α₁ ∧ (mscPaperA6Char2 α₁ α₄).α₂ = 0 ∧
    (mscPaperA6Char2 α₁ α₄).α₃ = 0 ∧ (mscPaperA6Char2 α₁ α₄).α₄ = α₄ ∧
    (mscPaperA6Char2 α₁ α₄).β₁ = 0 ∧ (mscPaperA6Char2 α₁ α₄).β₂ = 1 + α₁ ∧
    (mscPaperA6Char2 α₁ α₄).β₃ = α₁ ∧ (mscPaperA6Char2 α₁ α₄).β₄ = 0 := by
  unfold mscPaperA6Char2; simp

@[simp] theorem mscPaperA7Char2_entries (α₁ β₁ : R) :
    (mscPaperA7Char2 α₁ β₁).α₁ = α₁ ∧ (mscPaperA7Char2 α₁ β₁).α₂ = 1 ∧
    (mscPaperA7Char2 α₁ β₁).α₃ = 1 ∧ (mscPaperA7Char2 α₁ β₁).α₄ = 0 ∧
    (mscPaperA7Char2 α₁ β₁).β₁ = β₁ ∧ (mscPaperA7Char2 α₁ β₁).β₂ = 1 + α₁ ∧
    (mscPaperA7Char2 α₁ β₁).β₃ = α₁ ∧ (mscPaperA7Char2 α₁ β₁).β₄ = 1 := by
  unfold mscPaperA7Char2; simp

@[simp] theorem mscPaperA8Char2_entries (β₁ : R) :
    (mscPaperA8Char2 β₁).α₁ = 0 ∧ (mscPaperA8Char2 β₁).α₂ = 1 ∧
    (mscPaperA8Char2 β₁).α₃ = 1 ∧ (mscPaperA8Char2 β₁).α₄ = 1 ∧
    (mscPaperA8Char2 β₁).β₁ = β₁ ∧ (mscPaperA8Char2 β₁).β₂ = 0 ∧
    (mscPaperA8Char2 β₁).β₃ = 0 ∧ (mscPaperA8Char2 β₁).β₄ = 1 := by
  unfold mscPaperA8Char2; simp

@[simp] theorem mscPaperA9Char2_entries (β₁ : R) :
    (mscPaperA9Char2 β₁).α₁ = 0 ∧ (mscPaperA9Char2 β₁).α₂ = 0 ∧
    (mscPaperA9Char2 β₁).α₃ = 0 ∧ (mscPaperA9Char2 β₁).α₄ = 1 ∧
    (mscPaperA9Char2 β₁).β₁ = β₁ ∧ (mscPaperA9Char2 β₁).β₂ = 0 ∧
    (mscPaperA9Char2 β₁).β₃ = 0 ∧ (mscPaperA9Char2 β₁).β₄ = 0 := by
  unfold mscPaperA9Char2; simp

@[simp] theorem mscPaperA10Char2_entries (β₁ : R) :
    (mscPaperA10Char2 β₁).α₁ = 1 ∧ (mscPaperA10Char2 β₁).α₂ = 1 ∧
    (mscPaperA10Char2 β₁).α₃ = 1 ∧ (mscPaperA10Char2 β₁).α₄ = 0 ∧
    (mscPaperA10Char2 β₁).β₁ = β₁ ∧ (mscPaperA10Char2 β₁).β₂ = 1 ∧
    (mscPaperA10Char2 β₁).β₃ = 1 ∧ (mscPaperA10Char2 β₁).β₄ = 1 := by
  unfold mscPaperA10Char2; simp

@[simp] theorem mscPaperA11Char2_entries (β₁ : R) :
    (mscPaperA11Char2 β₁).α₁ = 0 ∧ (mscPaperA11Char2 β₁).α₂ = 1 ∧
    (mscPaperA11Char2 β₁).α₃ = 1 ∧ (mscPaperA11Char2 β₁).α₄ = 0 ∧
    (mscPaperA11Char2 β₁).β₁ = β₁ ∧ (mscPaperA11Char2 β₁).β₂ = 0 ∧
    (mscPaperA11Char2 β₁).β₃ = 0 ∧ (mscPaperA11Char2 β₁).β₄ = 1 := by
  unfold mscPaperA11Char2; simp

end PaperRepresentatives

/-- Characteristic-3 `A_{12,3}` representative from `main.tex` Theorem 7.9. -/
def mscPaperA12Char3 (R : Type*) [CommRing R] : TwoDimAlgebra.StructMatrix R :=
  ⟨1, 0, 0, 0, 1, -1, -1, 0⟩

@[simp] theorem mscPaperA12Char3_entries (R : Type*) [CommRing R] :
    (mscPaperA12Char3 R).α₁ = 1 ∧ (mscPaperA12Char3 R).α₂ = 0 ∧
    (mscPaperA12Char3 R).α₃ = 0 ∧ (mscPaperA12Char3 R).α₄ = 0 ∧
    (mscPaperA12Char3 R).β₁ = 1 ∧ (mscPaperA12Char3 R).β₂ = -1 ∧
    (mscPaperA12Char3 R).β₃ = -1 ∧ (mscPaperA12Char3 R).β₄ = 0 := by
  unfold mscPaperA12Char3; simp

end TwoDimBridge

/-! ### 4. Inductive families `𝒜_{n,constr.der}`, `𝒜_{n,constr.aut}`, and `𝒜^*_n` -/

section InductiveFamilies

/-- Inductively constructed family `𝒜_{n, constr.der}` of Section 3 (`n ≥ 2`). For `n = 2`,
these are the `mscPaperA1` algebras; for `n = m + 1` (`m ≥ 2`), these are `extendStructMatrix`
extensions satisfying `tr(A₁) ≠ 0` and full column rank `m` on `blockColTraceShift c'`. -/
def trivDerConstrSet (K : Type*) [Field K] : (n : ℕ) → Set (AlgStruct K n)
  | 0 => ∅
  | 1 => ∅
  | 2 => {c | ∃ α₁ α₂ α₄ β₁ : K, c = structMatrixToAlgStruct (mscPaperA1 α₁ α₂ α₄ β₁)}
  | m + 1 =>
    {c | ∃ (c' : AlgStruct K m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
      (colVec : Fin m → Fin m → K),
      c' ∈ trivDerConstrSet K m ∧ A₁.trace ≠ 0 ∧ (blockColTraceShift c').rank = m ∧
      c = extendStructMatrix c' A₁ colVec}

/-- Inductively constructed family `𝒜_{n, constr.aut}` of Section 4 (`n ≥ 2`). -/
def trivAutConstrSet (K : Type*) [Field K] : (n : ℕ) → Set (AlgStruct K n)
  | 0 => ∅
  | 1 => ∅
  | 2 => {c | ∃ α₁ α₂ α₄ β₁ : K, c = structMatrixToAlgStruct (mscPaperA1 α₁ α₂ α₄ β₁)}
  | m + 1 =>
    {c | ∃ (c' : AlgStruct K m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
      (colVec : Fin m → Fin m → K),
      c' ∈ trivAutConstrSet K m ∧ A₁.trace ≠ 0 ∧ (blockColTraceShift c').rank = m ∧
      c = extendStructMatrix c' A₁ colVec}

/-- `𝒜^*_n` (Section 6): simple algebras with trivial derivations and automorphisms (`n = 2`),
extended inductively via Theorem 5.1 (`n ≥ 3`). -/
def simpleConstrSet (K : Type*) [Field K] : (n : ℕ) → Set (AlgStruct K n)
  | 0 => ∅
  | 1 => ∅
  | 2 => {c | NonAssocAlgebra.IsSimple K c.Alg ∧ HasTrivDer K c.Alg ∧ HasTrivAut K c.Alg}
  | m + 1 =>
    {c | ∃ (c' : AlgStruct K m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
      (colVec : Fin m → Fin m → K),
      c' ∈ simpleConstrSet K m ∧ (∃ j : Fin m, A₁ 0 j.succ ≠ 0) ∧
      (blockColTraceShift c').rank = m ∧
      (blockColTraceShiftAug c' colVec).rank = m + 1 ∧
      c = extendStructMatrix c' A₁ colVec}

theorem trivDerConstrSet_two (K : Type*) [Field K] :
    trivDerConstrSet K 2 =
      {c | ∃ α₁ α₂ α₄ β₁ : K, c = structMatrixToAlgStruct (mscPaperA1 α₁ α₂ α₄ β₁)} :=
  (rfl)

theorem trivDerConstrSet_succ {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m) :
    trivDerConstrSet K (m + 1) =
      {c | ∃ (c' : AlgStruct K m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
        (colVec : Fin m → Fin m → K),
        c' ∈ trivDerConstrSet K m ∧ A₁.trace ≠ 0 ∧ (blockColTraceShift c').rank = m ∧
        c = extendStructMatrix c' A₁ colVec} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (rfl)

theorem trivAutConstrSet_two (K : Type*) [Field K] :
    trivAutConstrSet K 2 =
      {c | ∃ α₁ α₂ α₄ β₁ : K, c = structMatrixToAlgStruct (mscPaperA1 α₁ α₂ α₄ β₁)} :=
  (rfl)

theorem trivAutConstrSet_succ {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m) :
    trivAutConstrSet K (m + 1) =
      {c | ∃ (c' : AlgStruct K m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
        (colVec : Fin m → Fin m → K),
        c' ∈ trivAutConstrSet K m ∧ A₁.trace ≠ 0 ∧ (blockColTraceShift c').rank = m ∧
        c = extendStructMatrix c' A₁ colVec} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (rfl)

theorem simpleConstrSet_two (K : Type*) [Field K] :
    simpleConstrSet K 2 =
      {c | NonAssocAlgebra.IsSimple K c.Alg ∧ HasTrivDer K c.Alg ∧ HasTrivAut K c.Alg} :=
  (rfl)

theorem simpleConstrSet_succ {K : Type*} [Field K] {m : ℕ} (hm : 2 ≤ m) :
    simpleConstrSet K (m + 1) =
      {c | ∃ (c' : AlgStruct K m) (A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
        (colVec : Fin m → Fin m → K),
        c' ∈ simpleConstrSet K m ∧ (∃ j : Fin m, A₁ 0 j.succ ≠ 0) ∧
        (blockColTraceShift c').rank = m ∧
        (blockColTraceShiftAug c' colVec).rank = m + 1 ∧
        c = extendStructMatrix c' A₁ colVec} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (rfl)

end InductiveFamilies

end Papers.arxiv_2403_15104
