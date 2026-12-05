module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Civino and Valerio Fedele, "Binary bi-braces and applications to cryptography",
arXiv:2404.09315 (v1), https://arxiv.org/abs/2404.09315. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.LinearAlgebra.Pi
public import Papers.arxiv_2404_09315.BinaryEquivalences
public import Papers.arxiv_2404_09315.MatrixCongruence

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Direct Sums of Binary Alternating Algebras and Coordinate Block Decompositions

This module formalizes parallel (direct-sum) binary alternating algebras and binary bi-braces on
indexed product spaces $\bigoplus_i R_i$, coordinatewise decompositions of their socles,
annihilators, and square ideals, block decompositions of linear endomorphisms of finite direct sums,
and the block-matrix and shuffle-conjugation coordinate theory for finite direct sums
$\bigoplus_{i=1}^h (F^m \oplus F^d, \cdot_{\varphi_{B_i}})$ of nondegenerate matrix-sequence
algebras over an arbitrary field $F$.

## Main declarations

- **Parallel structures and submodule decompositions**: `BinaryAltAlgStr.pi`,
  `BinaryAltAlgStr.directSum`, `BinaryAltAlgStr.annihilatorSubmodule_pi`,
  `BinaryAltAlgStr.squareSubmodule_pi`, `BinaryBiBraceStr.pi`, `BinaryBiBraceStr.directSum`,
  `binaryBiBraceEquivBinaryAltAlg_pi`, `BinaryBiBraceStr.socle_pi`, `annihilator_pi_eq`,
  `squareSubmodule_pi_eq`, `finrank_directSum_matrixSeqAlg`.
- **Block decomposition of endomorphisms**: `piBlock`, `apply_eq_sum_piBlock`,
  `isMulHom_pi_iff_block_hom_and_orthog`, `piBlock_mul_eq_zero_of_range_le_annihilator`.
- **Coordinate block matrices, shuffle conjugation, and general automorphism `iff`**:
  `dsShuffleEquiv`, `dsAssembleUpper`, `isUnit_dsAssembleUpper_iff`, `dsBlock`, `dsBlockA`,
  `dsBlockC`, `dsBlockB21`, `dsBlockD`, `dsGlobalA`, `dsGlobalC`, `dsGlobalB21`, `dsGlobalD`,
  `submatrix_dsShuffleEquiv_eq_fromBlocks`, `isUnit_dsBlock_iff_of_dsBlockB21_eq_zero`,
  `directSumCoordEquiv`, `directSumRowEquiv`, `existsUnique_directSumRowEquiv`,
  `isMulHom_directSumRowEquiv_iff`, `BinaryAltAlgStr.mem_autBinaryAltAlg_conjBy_iff`,
  `isUnit_dsGlobalA_and_dsGlobalD_of_isMulHom`.

## Source correspondence

- `arXiv:2404.09315v1`, Section 2.2 (lines 134--139) and Section 5.4 (lines 931--1003, 1038--1042),
  recording $\dim_F \bigoplus_{i=1}^h (F^m \oplus F^d) = h(m + d)$ in
  `finrank_directSum_matrixSeqAlg`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2404_09315

/-! ### 1. Parallel Binary Structures and Submodule Decompositions on Product Spaces -/

section ParallelPi

variable {ι : Type*} {R : ι → Type*} [∀ i, AddCommGroup (R i)] [∀ i, Module (ZMod 2) (R i)]

/-- Coordinatewise (parallel) binary alternating algebra structure on $\prod_i R_i$. -/
def BinaryAltAlgStr.pi (A : ∀ i, BinaryAltAlgStr (R i)) : BinaryAltAlgStr (∀ i, R i) where
  mul x y i := (A i).mul (x i) (y i); mul_self x := funext fun i ↦ (A i).mul_self (x i)
  add_mul x y z := funext fun i ↦ (A i).add_mul (x i) (y i) (z i)
  mul_add x y z := funext fun i ↦ (A i).mul_add (x i) (y i) (z i)
  smul_mul δ x y := funext fun i ↦ (A i).smul_mul δ (x i) (y i)
  mul_smul δ x y := funext fun i ↦ (A i).mul_smul δ (x i) (y i)
  mul_mul_left x y z := funext fun i ↦ (A i).mul_mul_left (x i) (y i) (z i)
  mul_mul_right x y z := funext fun i ↦ (A i).mul_mul_right (x i) (y i) (z i)

/-- Definitional formula for multiplication in `BinaryAltAlgStr.pi`. -/
theorem BinaryAltAlgStr.pi_mul_def (A : ∀ i, BinaryAltAlgStr (R i)) (x y : ∀ i, R i) :
    (BinaryAltAlgStr.pi A).mul x y = fun i ↦ (A i).mul (x i) (y i) := rfl

@[simp, grind =] theorem BinaryAltAlgStr.pi_mul_apply (A : ∀ i, BinaryAltAlgStr (R i))
    (x y : ∀ i, R i) (i : ι) : (BinaryAltAlgStr.pi A).mul x y i = (A i).mul (x i) (y i) := rfl

/-- Coordinatewise decomposition of the annihilator of `BinaryAltAlgStr.pi`. -/
theorem BinaryAltAlgStr.annihilatorSubmodule_pi (A : ∀ i, BinaryAltAlgStr (R i)) :
    (BinaryAltAlgStr.pi A).annihilatorSubmodule =
      Submodule.pi Set.univ fun i ↦ (A i).annihilatorSubmodule := by
  classical
  ext x; simp only [BinaryAltAlgStr.mem_annihilatorSubmodule_iff, Submodule.mem_pi, Set.mem_univ,
    forall_true_left]
  exact ⟨fun hx i u ↦ by simpa [Pi.single_eq_same] using congrFun (hx (Pi.single i u)) i,
    fun hx y ↦ funext fun i ↦ hx i (y i)⟩

variable [Finite ι] in
/-- Coordinatewise decomposition of the square subspace of a finite `BinaryAltAlgStr.pi`. -/
theorem BinaryAltAlgStr.squareSubmodule_pi (A : ∀ i, BinaryAltAlgStr (R i)) :
    (BinaryAltAlgStr.pi A).squareSubmodule =
      Submodule.pi Set.univ fun i ↦ (A i).squareSubmodule := by
  classical
  cases nonempty_fintype ι; refine le_antisymm ?_ ?_
  · rw [BinaryAltAlgStr.squareSubmodule_def, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩ i _; exact (A i).mul_mem_squareSubmodule (x i) (y i)
  · intro x hx
    have hle : ∀ i : ι, ((A i).squareSubmodule).map (LinearMap.single (ZMod 2) R i) ≤
        (BinaryAltAlgStr.pi A).squareSubmodule := fun i ↦ by
      rw [Submodule.map_le_iff_le_comap, BinaryAltAlgStr.squareSubmodule_def, Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      have hsingle : LinearMap.single (ZMod 2) R i ((A i).mul u v) =
          (BinaryAltAlgStr.pi A).mul (Pi.single i u) (Pi.single i v) := by
        ext j; by_cases hij : j = i
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      change LinearMap.single (ZMod 2) R i ((A i).mul u v) ∈ (BinaryAltAlgStr.pi A).squareSubmodule
      rw [hsingle]; exact (BinaryAltAlgStr.pi A).mul_mem_squareSubmodule _ _
    have hx_sum : x = ∑ i : ι, LinearMap.single (ZMod 2) R i (x i) := by
      ext j; simp [Finset.sum_apply]
    rw [hx_sum]; exact Submodule.sum_mem _ fun i _ ↦ hle i (Submodule.mem_map_of_mem (hx i trivial))

/-- Coordinatewise (parallel) binary bi-brace structure on $\prod_i R_i$. -/
def BinaryBiBraceStr.pi (s : ∀ i, BinaryBiBraceStr (R i)) : BinaryBiBraceStr (∀ i, R i) where
  circ x y i := (s i).circ (x i) (y i); circ_self x := funext fun i ↦ (s i).circ_self (x i)
  circ_assoc x y z := funext fun i ↦ (s i).circ_assoc (x i) (y i) (z i)
  add_circ x y z := funext fun i ↦ (s i).add_circ (x i) (y i) (z i)
  circ_add_right x y z := funext fun i ↦ (s i).circ_add_right (x i) (y i) (z i)
  smul_circ δ x y := funext fun i ↦ (s i).smul_circ δ (x i) (y i)

/-- Definitional formula for the circle operation in `BinaryBiBraceStr.pi`. -/
theorem BinaryBiBraceStr.pi_circ_def (s : ∀ i, BinaryBiBraceStr (R i)) (x y : ∀ i, R i) :
    (BinaryBiBraceStr.pi s).circ x y = fun i ↦ (s i).circ (x i) (y i) := rfl

@[simp, grind =] theorem BinaryBiBraceStr.pi_circ_apply (s : ∀ i, BinaryBiBraceStr (R i))
    (x y : ∀ i, R i) (i : ι) : (BinaryBiBraceStr.pi s).circ x y i = (s i).circ (x i) (y i) := rfl
@[simp, grind =] theorem BinaryBiBraceStr.pi_mul_apply (s : ∀ i, BinaryBiBraceStr (R i))
    (x y : ∀ i, R i) (i : ι) : (BinaryBiBraceStr.pi s).mul x y i = (s i).mul (x i) (y i) := rfl
@[simp, grind =] theorem BinaryBiBraceStr.pi_tauPerm_apply (s : ∀ i, BinaryBiBraceStr (R i))
    (y x : ∀ i, R i) (i : ι) :
    (BinaryBiBraceStr.pi s).tauPerm y x i = (s i).tauPerm (y i) (x i) := rfl

/-- Compatibility of `binaryBiBraceEquivBinaryAltAlg` with `BinaryBiBraceStr.pi`. -/
@[simp] theorem binaryBiBraceEquivBinaryAltAlg_pi (s : ∀ i, BinaryBiBraceStr (R i)) :
    binaryBiBraceEquivBinaryAltAlg (BinaryBiBraceStr.pi s) =
      BinaryAltAlgStr.pi fun i ↦ binaryBiBraceEquivBinaryAltAlg (s i) := by ext x y; rfl

/-- Compatibility of `binaryBiBraceEquivBinaryAltAlg.symm` with `BinaryAltAlgStr.pi`. -/
@[simp] theorem binaryBiBraceEquivBinaryAltAlg_symm_pi (A : ∀ i, BinaryAltAlgStr (R i)) :
    binaryBiBraceEquivBinaryAltAlg.symm (BinaryAltAlgStr.pi A) =
      BinaryBiBraceStr.pi fun i ↦ binaryBiBraceEquivBinaryAltAlg.symm (A i) := by ext x y; rfl

/-- Coordinatewise decomposition of the socle of `BinaryBiBraceStr.pi`. -/
theorem BinaryBiBraceStr.socle_pi (s : ∀ i, BinaryBiBraceStr (R i)) :
    (BinaryBiBraceStr.pi s).socle = Submodule.pi Set.univ fun i ↦ (s i).socle := by
  rw [BinaryBiBraceStr.socle_eq_annihilatorSubmodule, binaryBiBraceEquivBinaryAltAlg_pi,
    BinaryAltAlgStr.annihilatorSubmodule_pi]
  congr 1; ext i : 1; exact ((s i).socle_eq_annihilatorSubmodule).symm

end ParallelPi

section HomogeneousDirectSum

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]

/-- Homogeneous $h$-fold direct-sum binary alternating algebra on $\mathrm{Fin}\, h \to R$. -/
def BinaryAltAlgStr.directSum (h : ℕ) (A : BinaryAltAlgStr R) : BinaryAltAlgStr (Fin h → R) :=
  BinaryAltAlgStr.pi fun _ ↦ A

/-- Definitional equality for `BinaryAltAlgStr.directSum`. -/
theorem BinaryAltAlgStr.directSum_def (h : ℕ) (A : BinaryAltAlgStr R) :
    BinaryAltAlgStr.directSum h A = BinaryAltAlgStr.pi (fun _ : Fin h ↦ A) := rfl

@[simp, grind =] theorem BinaryAltAlgStr.directSum_mul_apply (h : ℕ) (A : BinaryAltAlgStr R)
    (x y : Fin h → R) (i : Fin h) : (BinaryAltAlgStr.directSum h A).mul x y i = A.mul (x i) (y i) :=
  rfl

/-- Homogeneous $h$-fold parallel binary bi-brace on $\mathrm{Fin}\, h \to R$. -/
def BinaryBiBraceStr.directSum (h : ℕ) (s : BinaryBiBraceStr R) : BinaryBiBraceStr (Fin h → R) :=
  BinaryBiBraceStr.pi fun _ ↦ s

/-- Definitional equality for `BinaryBiBraceStr.directSum`. -/
theorem BinaryBiBraceStr.directSum_def (h : ℕ) (s : BinaryBiBraceStr R) :
    BinaryBiBraceStr.directSum h s = BinaryBiBraceStr.pi (fun _ : Fin h ↦ s) := rfl

@[simp, grind =] theorem BinaryBiBraceStr.directSum_circ_apply (h : ℕ) (s : BinaryBiBraceStr R)
    (x y : Fin h → R) (i : Fin h) :
    (BinaryBiBraceStr.directSum h s).circ x y i = s.circ (x i) (y i) := rfl
@[simp, grind =] theorem BinaryBiBraceStr.directSum_mul_apply (h : ℕ) (s : BinaryBiBraceStr R)
    (x y : Fin h → R) (i : Fin h) :
    (BinaryBiBraceStr.directSum h s).mul x y i = s.mul (x i) (y i) := rfl

/-- Compatibility of `binaryBiBraceEquivBinaryAltAlg` with homogeneous `directSum`. -/
@[simp] theorem binaryBiBraceEquivBinaryAltAlg_directSum (h : ℕ) (s : BinaryBiBraceStr R) :
    binaryBiBraceEquivBinaryAltAlg (BinaryBiBraceStr.directSum h s) =
      BinaryAltAlgStr.directSum h (binaryBiBraceEquivBinaryAltAlg s) := by ext x y; rfl

end HomogeneousDirectSum

section PiAlgebraSubmodules

/-- $\mathrm{Ann}(\prod_i R_i) = \prod_i \mathrm{Ann}(R_i)$ for an indexed product of algebras. -/
theorem annihilator_pi_eq {F ι : Type*} [CommSemiring F] {R : ι → Type*}
    [∀ i, NonUnitalNonAssocSemiring (R i)] [∀ i, Module F (R i)]
    [∀ i, IsScalarTower F (R i) (R i)] [∀ i, SMulCommClass F (R i) (R i)] :
    NonAssocAlgebra.annihilator F (∀ i, R i) =
      Submodule.pi Set.univ fun i ↦ NonAssocAlgebra.annihilator F (R i) := by
  classical
  ext x; simp only [NonAssocAlgebra.mem_annihilator_iff, Submodule.mem_pi, Set.mem_univ,
    forall_true_left]
  refine ⟨fun hx i u ↦ ?_, fun hx y ↦
    ⟨funext fun i ↦ (hx i (y i)).1, funext fun i ↦ (hx i (y i)).2⟩⟩
  have h := hx (Pi.single i u)
  exact ⟨by simpa [Pi.single_eq_same] using congrFun h.1 i,
    by simpa [Pi.single_eq_same] using congrFun h.2 i⟩

/-- $(\bigoplus_i R_i)^2 = \bigoplus_i R_i^2$ for a finite product of non-associative algebras. -/
theorem squareSubmodule_pi_eq {F ι : Type*} [CommSemiring F] [Finite ι] {R : ι → Type*}
    [∀ i, NonUnitalNonAssocSemiring (R i)] [∀ i, Module F (R i)] :
    NonAssocAlgebra.squareSubmodule F (∀ i, R i) =
      Submodule.pi Set.univ fun i ↦ NonAssocAlgebra.squareSubmodule F (R i) := by
  classical
  cases nonempty_fintype ι; refine le_antisymm ?_ ?_
  · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _ i _; exact NonAssocAlgebra.mul_mem_squareSubmodule (x i) (y i)
  · intro x hx
    have hle : ∀ i : ι, (NonAssocAlgebra.squareSubmodule F (R i)).map (LinearMap.single F R i) ≤
        NonAssocAlgebra.squareSubmodule F (∀ j, R j) := fun i ↦ by
      rw [Submodule.map_le_iff_le_comap, NonAssocAlgebra.squareSubmodule_def,
        NonAssocAlgebra.mulSubmodule_le_iff]
      intro u _ v _
      have hsingle : LinearMap.single F R i (u * v) = Pi.single i u * Pi.single i v := by
        ext j; by_cases hij : j = i
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      change LinearMap.single F R i (u * v) ∈ NonAssocAlgebra.squareSubmodule F (∀ j, R j)
      rw [hsingle]; exact NonAssocAlgebra.mul_mem_squareSubmodule _ _
    have hx_sum : x = ∑ i : ι, LinearMap.single F R i (x i) := by ext j; simp [Finset.sum_apply]
    rw [hx_sum]; exact Submodule.sum_mem _ fun i _ ↦ hle i (Submodule.mem_map_of_mem (hx i trivial))

/-- Dimension $\dim_F (\prod_{i : \mathrm{Fin}\, h} \mathrm{MatrixSeqAlg}(B_i)) = h(m + d)$. -/
theorem finrank_pi_matrixSeqAlg {F : Type*} [Field F] {h m d : ℕ}
    (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F) :
    Module.finrank F (∀ i : Fin h, MatrixSeqAlg (B i)) = h * (m + d) := by
  let e : (∀ i : Fin h, MatrixSeqAlg (B i)) ≃ₗ[F] (Fin h → (Fin m → F) × (Fin d → F)) :=
    LinearEquiv.piCongrRight fun i ↦ BilinProdAlg.equivProd (matrixSeqBilin (B i))
  rw [e.finrank_eq, Module.finrank_pi_fintype]; simp [Module.finrank_prod]

/-- Exact linear dimension $\dim_F (\mathrm{Fin}\, h \to \mathrm{MatrixSeqAlg}(B)) = h(m + d)$. -/
theorem finrank_directSum_matrixSeqAlg {F : Type*} [Field F] {m d : ℕ} (h : ℕ)
    (B : Fin d → Matrix (Fin m) (Fin m) F) :
    Module.finrank F (Fin h → MatrixSeqAlg B) = h * (m + d) :=
  finrank_pi_matrixSeqAlg fun _ ↦ B

end PiAlgebraSubmodules

/-! ### 2. General Block Decomposition of Linear Endomorphisms on Finite Direct Sums -/

section BlockDecomposition

/-- The $(i, j)$ block $g_{i,j} : R_i \to_F R_j$ of $L : (\prod_k R_k) \to_F (\prod_k R_k)$. -/
def piBlock {F ι : Type*} [Semiring F] [DecidableEq ι] {R : ι → Type*}
    [∀ i, AddCommMonoid (R i)] [∀ i, Module F (R i)]
    (L : (∀ i, R i) →ₗ[F] (∀ i, R i)) (i j : ι) : R i →ₗ[F] R j :=
  (LinearMap.proj j).comp (L.comp (LinearMap.single F R i))

/-- Definitional formula for `piBlock`. -/
theorem piBlock_def {F ι : Type*} [Semiring F] [DecidableEq ι] {R : ι → Type*}
    [∀ i, AddCommMonoid (R i)] [∀ i, Module F (R i)] (L : (∀ i, R i) →ₗ[F] (∀ i, R i)) (i j : ι) :
    piBlock L i j = (LinearMap.proj j).comp (L.comp (LinearMap.single F R i)) := rfl

@[simp, grind =] theorem piBlock_apply {F ι : Type*} [Semiring F] [DecidableEq ι] {R : ι → Type*}
    [∀ i, AddCommMonoid (R i)] [∀ i, Module F (R i)] (L : (∀ i, R i) →ₗ[F] (∀ i, R i)) (i j : ι)
    (u : R i) : piBlock L i j u = L (Pi.single i u) j := rfl

/-- Reconstruction $(L x)_j = \sum_i g_{i,j}(x_i)$ from blocks `piBlock L i j`. -/
theorem apply_eq_sum_piBlock {F ι : Type*} [Semiring F] [Fintype ι] [DecidableEq ι]
    {R : ι → Type*} [∀ i, AddCommMonoid (R i)] [∀ i, Module F (R i)]
    (L : (∀ i, R i) →ₗ[F] (∀ i, R i)) (x : ∀ i, R i) (j : ι) :
    L x j = ∑ i : ι, piBlock L i j (x i) := by
  have hx : x = ∑ i : ι, LinearMap.single F R i (x i) := by ext k; simp [Finset.sum_apply]
  conv_lhs => rw [hx]
  rw [map_sum, Finset.sum_apply]; rfl

/-- An $F$-linear map $L$ on $\bigoplus_i R_i$ preserves multiplication iff every block
`piBlock L i j` is a homomorphism and distinct-row blocks in each column have orthogonal images. -/
theorem isMulHom_pi_iff_block_hom_and_orthog {F ι : Type*} [CommSemiring F] [Finite ι]
    [DecidableEq ι] {R : ι → Type*} [∀ i, NonUnitalNonAssocSemiring (R i)] [∀ i, Module F (R i)]
    (L : (∀ i, R i) →ₗ[F] (∀ i, R i)) :
    (∀ x y : ∀ i, R i, L (x * y) = L x * L y) ↔
      (∀ (i j : ι) (u v : R i), piBlock L i j (u * v) = piBlock L i j u * piBlock L i j v) ∧
      (∀ (i l j : ι), i ≠ l → ∀ (u : R i) (v : R l), piBlock L i j u * piBlock L l j v = 0) := by
  cases nonempty_fintype ι; constructor
  · intro hmul; refine ⟨fun i j u v ↦ ?_, fun i l j hil u v ↦ ?_⟩
    · have hsingle : (Pi.single i u : ∀ k, R k) * Pi.single i v = Pi.single i (u * v) := by
        ext k; by_cases hki : k = i
        · subst hki; simp
        · simp [Pi.single_eq_of_ne hki]
      simpa [piBlock_apply, hsingle] using congrFun (hmul (Pi.single i u) (Pi.single i v)) j
    · have hzero : (Pi.single i u : ∀ k, R k) * Pi.single l v = 0 := by
        ext k; by_cases hki : k = i
        · subst hki; simp [Pi.single_eq_of_ne hil]
        · simp [Pi.single_eq_of_ne hki]
      have hj := congrFun (hmul (Pi.single i u) (Pi.single l v)) j
      rw [hzero, map_zero, Pi.zero_apply] at hj; exact hj.symm
  · rintro ⟨hhom, horth⟩ x y; ext j
    rw [apply_eq_sum_piBlock, Pi.mul_apply, apply_eq_sum_piBlock L x j,
      apply_eq_sum_piBlock L y j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.mul_apply, hhom i j (x i) (y i), Finset.mul_sum,
      Finset.sum_eq_single i (fun l _ hli ↦ horth i l j hli.symm (x i) (y l))
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]

/-- Sufficient condition for block-image orthogonality when one block maps into the annihilator. -/
theorem piBlock_mul_eq_zero_of_range_le_annihilator {F ι : Type*} [CommSemiring F] [DecidableEq ι]
    {R : ι → Type*} [∀ i, NonUnitalNonAssocSemiring (R i)] [∀ i, Module F (R i)]
    [∀ i, IsScalarTower F (R i) (R i)] [∀ i, SMulCommClass F (R i) (R i)]
    (L : (∀ i, R i) →ₗ[F] (∀ i, R i)) {i l j : ι}
    (h : LinearMap.range (piBlock L i j) ≤ NonAssocAlgebra.annihilator F (R j) ∨
      LinearMap.range (piBlock L l j) ≤ NonAssocAlgebra.annihilator F (R j))
    (u : R i) (v : R l) : piBlock L i j u * piBlock L l j v = 0 :=
  h.elim (fun hi ↦ (hi (LinearMap.mem_range_self _ u) _).1)
    (fun hl ↦ (hl (LinearMap.mem_range_self _ v) _).2)

end BlockDecomposition

/-! ### 3. Coordinate Block Matrices, Shuffle Equivalence, and Automorphisms of $\bigoplus_i R_i$ -/

section ShuffleAndGLBlocks

variable {R : Type*} {h m d : ℕ}

/-- Coordinate shuffle equivalence grouping all $V$-coordinates before all $W$-coordinates. -/
def dsShuffleEquiv : Fin h × (Fin m ⊕ Fin d) ≃ (Fin h × Fin m) ⊕ (Fin h × Fin d) :=
  Equiv.prodSumDistrib (Fin h) (Fin m) (Fin d)

@[simp, grind =] theorem dsShuffleEquiv_inl (i : Fin h) (p : Fin m) :
    dsShuffleEquiv (d := d) (i, Sum.inl p) = Sum.inl (i, p) := rfl
@[simp, grind =] theorem dsShuffleEquiv_inr (i : Fin h) (q : Fin d) :
    dsShuffleEquiv (m := m) (i, Sum.inr q) = Sum.inr (i, q) := rfl
@[simp, grind =] theorem dsShuffleEquiv_symm_inl (p : Fin h × Fin m) :
    (dsShuffleEquiv (d := d)).symm (Sum.inl p) = (p.1, Sum.inl p.2) := rfl
@[simp, grind =] theorem dsShuffleEquiv_symm_inr (q : Fin h × Fin d) :
    (dsShuffleEquiv (m := m)).symm (Sum.inr q) = (q.1, Sum.inr q.2) := rfl

private lemma submatrix_dsShuffleEquiv_raw
    (M : Matrix (Fin h × (Fin m ⊕ Fin d)) (Fin h × (Fin m ⊕ Fin d)) R) :
    M.submatrix dsShuffleEquiv.symm dsShuffleEquiv.symm = Matrix.fromBlocks
      (Matrix.of fun (p q : Fin h × Fin m) ↦ M (p.1, Sum.inl p.2) (q.1, Sum.inl q.2))
      (Matrix.of fun (p : Fin h × Fin m) (q : Fin h × Fin d) ↦
        M (p.1, Sum.inl p.2) (q.1, Sum.inr q.2))
      (Matrix.of fun (p : Fin h × Fin d) (q : Fin h × Fin m) ↦
        M (p.1, Sum.inr p.2) (q.1, Sum.inl q.2))
      (Matrix.of fun (p q : Fin h × Fin d) ↦ M (p.1, Sum.inr p.2) (q.1, Sum.inr q.2)) := by
  ext r s; rcases r with ⟨i, p⟩ | ⟨i, p⟩ <;> rcases s with ⟨j, q⟩ | ⟨j, q⟩ <;> rfl

variable [Zero R] in
/-- Assemble an $h \times h$ family of upper block-triangular $(m + d) \times (m + d)$ blocks. -/
def dsAssembleUpper (A : Fin h → Fin h → Matrix (Fin m) (Fin m) R)
    (C : Fin h → Fin h → Matrix (Fin m) (Fin d) R) (D : Fin h → Fin h → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin h × (Fin m ⊕ Fin d)) (Fin h × (Fin m ⊕ Fin d)) R :=
  fun ip jq ↦ Matrix.fromBlocks (A ip.1 jq.1) (C ip.1 jq.1) 0 (D ip.1 jq.1) ip.2 jq.2

@[simp, grind =] theorem dsAssembleUpper_inl_inl [Zero R]
    (A : Fin h → Fin h → Matrix (Fin m) (Fin m) R) (C : Fin h → Fin h → Matrix (Fin m) (Fin d) R)
    (D : Fin h → Fin h → Matrix (Fin d) (Fin d) R) (i j : Fin h) (p q : Fin m) :
    dsAssembleUpper A C D (i, Sum.inl p) (j, Sum.inl q) = A i j p q := rfl
@[simp, grind =] theorem dsAssembleUpper_inl_inr [Zero R]
    (A : Fin h → Fin h → Matrix (Fin m) (Fin m) R) (C : Fin h → Fin h → Matrix (Fin m) (Fin d) R)
    (D : Fin h → Fin h → Matrix (Fin d) (Fin d) R) (i j : Fin h) (p : Fin m) (q : Fin d) :
    dsAssembleUpper A C D (i, Sum.inl p) (j, Sum.inr q) = C i j p q := rfl
@[simp, grind =] theorem dsAssembleUpper_inr_inl [Zero R]
    (A : Fin h → Fin h → Matrix (Fin m) (Fin m) R) (C : Fin h → Fin h → Matrix (Fin m) (Fin d) R)
    (D : Fin h → Fin h → Matrix (Fin d) (Fin d) R) (i j : Fin h) (p : Fin d) (q : Fin m) :
    dsAssembleUpper A C D (i, Sum.inr p) (j, Sum.inl q) = 0 := rfl
@[simp, grind =] theorem dsAssembleUpper_inr_inr [Zero R]
    (A : Fin h → Fin h → Matrix (Fin m) (Fin m) R) (C : Fin h → Fin h → Matrix (Fin m) (Fin d) R)
    (D : Fin h → Fin h → Matrix (Fin d) (Fin d) R) (i j : Fin h) (p q : Fin d) :
    dsAssembleUpper A C D (i, Sum.inr p) (j, Sum.inr q) = D i j p q := rfl

variable [CommRing R] in
/-- Invertibility criterion for any raw matrix $M$ whose bottom-left global block vanishes. -/
theorem isUnit_iff_isUnit_dsGlobalA_and_dsGlobalD_of_zero
    {M : Matrix (Fin h × (Fin m ⊕ Fin d)) (Fin h × (Fin m ⊕ Fin d)) R}
    (hB21 : ∀ (i j : Fin h) (p : Fin d) (q : Fin m), M (i, Sum.inr p) (j, Sum.inl q) = 0) :
    IsUnit M ↔
      IsUnit (Matrix.of fun (p q : Fin h × Fin m) ↦ M (p.1, Sum.inl p.2) (q.1, Sum.inl q.2)) ∧
      IsUnit (Matrix.of fun (p q : Fin h × Fin d) ↦ M (p.1, Sum.inr p.2) (q.1, Sum.inr q.2)) := by
  have h0 : (Matrix.of fun (p : Fin h × Fin d) (q : Fin h × Fin m) ↦
      M (p.1, Sum.inr p.2) (q.1, Sum.inl q.2)) = 0 := Matrix.ext fun p q ↦ hB21 p.1 q.1 p.2 q.2
  rw [← Matrix.isUnit_submatrix_equiv dsShuffleEquiv.symm dsShuffleEquiv.symm,
    submatrix_dsShuffleEquiv_raw, h0, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁,
    IsUnit.mul_iff, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det]

variable [CommRing R] in
/-- `dsAssembleUpper A C D` is invertible iff both global diagonal block matrices are invertible. -/
theorem isUnit_dsAssembleUpper_iff (A : Fin h → Fin h → Matrix (Fin m) (Fin m) R)
    (C : Fin h → Fin h → Matrix (Fin m) (Fin d) R) (D : Fin h → Fin h → Matrix (Fin d) (Fin d) R) :
    IsUnit (dsAssembleUpper A C D) ↔
      IsUnit (Matrix.of fun (p q : Fin h × Fin m) ↦ A p.1 q.1 p.2 q.2) ∧
      IsUnit (Matrix.of fun (p q : Fin h × Fin d) ↦ D p.1 q.1 p.2 q.2) :=
  isUnit_iff_isUnit_dsGlobalA_and_dsGlobalD_of_zero fun _ _ _ _ ↦ rfl

variable [Semiring R]

/-- The $(i, j)$ block $g_{i,j} \in M_{m+d}(R)$ of `G`. -/
def dsBlock (G : GL (Fin h × (Fin m ⊕ Fin d)) R) (i j : Fin h) :
    Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) R := Matrix.of fun p q ↦ G.val (i, p) (j, q)
/-- Top-left $m \times m$ subblock $A_{i,j}$ of `dsBlock G i j`. -/
def dsBlockA (G : GL (Fin h × (Fin m ⊕ Fin d)) R) (i j : Fin h) : Matrix (Fin m) (Fin m) R :=
  (dsBlock G i j).toBlocks₁₁
/-- Top-right $m \times d$ subblock $C_{i,j}$ of `dsBlock G i j`. -/
def dsBlockC (G : GL (Fin h × (Fin m ⊕ Fin d)) R) (i j : Fin h) : Matrix (Fin m) (Fin d) R :=
  (dsBlock G i j).toBlocks₁₂
/-- Bottom-left $d \times m$ subblock of `dsBlock G i j`. -/
def dsBlockB21 (G : GL (Fin h × (Fin m ⊕ Fin d)) R) (i j : Fin h) : Matrix (Fin d) (Fin m) R :=
  (dsBlock G i j).toBlocks₂₁
/-- Bottom-right $d \times d$ subblock $D_{i,j}$ of `dsBlock G i j`. -/
def dsBlockD (G : GL (Fin h × (Fin m ⊕ Fin d)) R) (i j : Fin h) : Matrix (Fin d) (Fin d) R :=
  (dsBlock G i j).toBlocks₂₂
/-- Global $hm \times hm$ top-left matrix $A = (A_{i,j})$ of `G`. -/
def dsGlobalA (G : GL (Fin h × (Fin m ⊕ Fin d)) R) : Matrix (Fin h × Fin m) (Fin h × Fin m) R :=
  Matrix.of fun p q ↦ dsBlockA G p.1 q.1 p.2 q.2
/-- Global $hm \times hd$ top-right matrix $C = (C_{i,j})$ of `G`. -/
def dsGlobalC (G : GL (Fin h × (Fin m ⊕ Fin d)) R) : Matrix (Fin h × Fin m) (Fin h × Fin d) R :=
  Matrix.of fun p q ↦ dsBlockC G p.1 q.1 p.2 q.2
/-- Global $hd \times hm$ bottom-left matrix of `G`. -/
def dsGlobalB21 (G : GL (Fin h × (Fin m ⊕ Fin d)) R) : Matrix (Fin h × Fin d) (Fin h × Fin m) R :=
  Matrix.of fun p q ↦ dsBlockB21 G p.1 q.1 p.2 q.2
/-- Global $hd \times hd$ bottom-right matrix $D = (D_{i,j})$ of `G`. -/
def dsGlobalD (G : GL (Fin h × (Fin m ⊕ Fin d)) R) : Matrix (Fin h × Fin d) (Fin h × Fin d) R :=
  Matrix.of fun p q ↦ dsBlockD G p.1 q.1 p.2 q.2

@[simp, grind =] theorem dsBlock_apply (G : GL (Fin h × (Fin m ⊕ Fin d)) R) (i j : Fin h)
    (p q : Fin m ⊕ Fin d) : dsBlock G i j p q = G.val (i, p) (j, q) := rfl
@[simp, grind =] theorem dsBlockA_apply (G : GL (Fin h × (Fin m ⊕ Fin d)) R) (i j : Fin h)
    (p q : Fin m) : dsBlockA G i j p q = G.val (i, Sum.inl p) (j, Sum.inl q) := rfl
@[simp, grind =] theorem dsBlockC_apply (G : GL (Fin h × (Fin m ⊕ Fin d)) R) (i j : Fin h)
    (p : Fin m) (q : Fin d) : dsBlockC G i j p q = G.val (i, Sum.inl p) (j, Sum.inr q) := rfl
@[simp, grind =] theorem dsBlockB21_apply (G : GL (Fin h × (Fin m ⊕ Fin d)) R) (i j : Fin h)
    (p : Fin d) (q : Fin m) : dsBlockB21 G i j p q = G.val (i, Sum.inr p) (j, Sum.inl q) := rfl
@[simp, grind =] theorem dsBlockD_apply (G : GL (Fin h × (Fin m ⊕ Fin d)) R) (i j : Fin h)
    (p q : Fin d) : dsBlockD G i j p q = G.val (i, Sum.inr p) (j, Sum.inr q) := rfl
@[simp, grind =] theorem dsGlobalA_apply (G : GL (Fin h × (Fin m ⊕ Fin d)) R)
    (p q : Fin h × Fin m) : dsGlobalA G p q = dsBlockA G p.1 q.1 p.2 q.2 := rfl
@[simp, grind =] theorem dsGlobalC_apply (G : GL (Fin h × (Fin m ⊕ Fin d)) R)
    (p : Fin h × Fin m) (q : Fin h × Fin d) : dsGlobalC G p q = dsBlockC G p.1 q.1 p.2 q.2 := rfl
@[simp, grind =] theorem dsGlobalB21_apply (G : GL (Fin h × (Fin m ⊕ Fin d)) R)
    (p : Fin h × Fin d) (q : Fin h × Fin m) :
    dsGlobalB21 G p q = dsBlockB21 G p.1 q.1 p.2 q.2 := rfl
@[simp, grind =] theorem dsGlobalD_apply (G : GL (Fin h × (Fin m ⊕ Fin d)) R)
    (p q : Fin h × Fin d) : dsGlobalD G p q = dsBlockD G p.1 q.1 p.2 q.2 := rfl

/-- Decomposition of `dsBlock G i j` into its four subblocks via `Matrix.fromBlocks`. -/
theorem dsBlock_eq_fromBlocks (G : GL (Fin h × (Fin m ⊕ Fin d)) R) (i j : Fin h) :
    dsBlock G i j =
      Matrix.fromBlocks (dsBlockA G i j) (dsBlockC G i j) (dsBlockB21 G i j) (dsBlockD G i j) :=
  (Matrix.fromBlocks_toBlocks (dsBlock G i j)).symm

/-- Reindexing `G.val` along `dsShuffleEquiv` yields the global $2 \times 2$ block matrix. -/
theorem submatrix_dsShuffleEquiv_eq_fromBlocks (G : GL (Fin h × (Fin m ⊕ Fin d)) R) :
    G.val.submatrix dsShuffleEquiv.symm dsShuffleEquiv.symm =
      Matrix.fromBlocks (dsGlobalA G) (dsGlobalC G) (dsGlobalB21 G) (dsGlobalD G) :=
  submatrix_dsShuffleEquiv_raw G.val

@[simp, grind =] theorem dsBlockD_one_self (i : Fin h) :
    dsBlockD (1 : GL (Fin h × (Fin m ⊕ Fin d)) R) i i = 1 := by
  ext p q; simp [dsBlockD_apply, Matrix.one_apply]
@[simp, grind =] theorem dsBlockD_one_of_ne {i j : Fin h} (hij : i ≠ j) :
    dsBlockD (1 : GL (Fin h × (Fin m ⊕ Fin d)) R) i j = 0 := by ext p q; simp [dsBlockD_apply, hij]

/-- `dsGlobalB21 G = 0` holds if and only if every bottom-left block `dsBlockB21 G i j` is zero. -/
theorem dsGlobalB21_eq_zero_iff {G : GL (Fin h × (Fin m ⊕ Fin d)) R} :
    dsGlobalB21 G = 0 ↔ ∀ i j : Fin h, dsBlockB21 G i j = 0 :=
  ⟨fun h0 i j ↦ Matrix.ext fun p q ↦ by simpa using congrFun (congrFun h0 (i, p)) (j, q),
   fun h0 ↦ Matrix.ext fun p q ↦ by simpa using congrFun (congrFun (h0 p.1 q.1) p.2) q.2⟩

end ShuffleAndGLBlocks

section DirectSumRowAction

variable {F : Type*} [Field F] {h m d : ℕ}

/-- Coordinate $F$-linear equivalence flattening $\prod_i \mathrm{MatrixSeqAlg}(B_i)$ to rows. -/
def directSumCoordEquiv (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F) :
    (∀ i : Fin h, MatrixSeqAlg (B i)) ≃ₗ[F] (Fin h × (Fin m ⊕ Fin d) → F) where
  toFun x p := Sum.elim (x p.1).fst (x p.1).snd p.2
  invFun v i := ⟨fun p ↦ v (i, Sum.inl p), fun q ↦ v (i, Sum.inr q)⟩
  left_inv _ := funext fun _ ↦ BilinProdAlg.ext rfl rfl
  right_inv _ := funext fun ⟨_, s⟩ ↦ by cases s <;> rfl
  map_add' _ _ := funext fun ⟨_, s⟩ ↦ by cases s <;> rfl
  map_smul' _ _ := funext fun ⟨_, s⟩ ↦ by cases s <;> rfl

@[simp, grind =] theorem directSumCoordEquiv_apply_inl
    (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F) (x : ∀ i : Fin h, MatrixSeqAlg (B i))
    (i : Fin h) (p : Fin m) : directSumCoordEquiv B x (i, Sum.inl p) = (x i).fst p := rfl
@[simp, grind =] theorem directSumCoordEquiv_apply_inr
    (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F) (x : ∀ i : Fin h, MatrixSeqAlg (B i))
    (i : Fin h) (q : Fin d) : directSumCoordEquiv B x (i, Sum.inr q) = (x i).snd q := rfl
@[simp, grind =] theorem directSumCoordEquiv_symm_apply_fst
    (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F) (v : Fin h × (Fin m ⊕ Fin d) → F) (i : Fin h)
    (p : Fin m) : ((directSumCoordEquiv B).symm v i).fst p = v (i, Sum.inl p) := rfl
@[simp, grind =] theorem directSumCoordEquiv_symm_apply_snd
    (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F) (v : Fin h × (Fin m ⊕ Fin d) → F) (i : Fin h)
    (q : Fin d) : ((directSumCoordEquiv B).symm v i).snd q = v (i, Sum.inr q) := rfl

/-- Right-multiplication $F$-linear automorphism of $\prod_i \mathrm{MatrixSeqAlg}(B_i)$ by `G`. -/
def directSumRowEquiv (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F)
    (G : GL (Fin h × (Fin m ⊕ Fin d)) F) :
    (∀ i : Fin h, MatrixSeqAlg (B i)) ≃ₗ[F] (∀ i : Fin h, MatrixSeqAlg (B i)) where
  toFun x := (directSumCoordEquiv B).symm (directSumCoordEquiv B x ᵥ* G.val)
  invFun y := (directSumCoordEquiv B).symm (directSumCoordEquiv B y ᵥ* G.inv)
  left_inv _ := by simp [Matrix.vecMul_vecMul]
  right_inv _ := by simp [Matrix.vecMul_vecMul]
  map_add' _ _ := by simp [map_add, Matrix.add_vecMul]
  map_smul' _ _ := by simp [map_smul, Matrix.smul_vecMul]

/-- Definitional formula for `directSumRowEquiv`. -/
theorem directSumRowEquiv_def (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F)
    (G : GL (Fin h × (Fin m ⊕ Fin d)) F) (x : ∀ i : Fin h, MatrixSeqAlg (B i)) :
    directSumRowEquiv B G x =
      (directSumCoordEquiv B).symm (directSumCoordEquiv B x ᵥ* G.val) := rfl

@[simp, grind =] theorem directSumRowEquiv_one (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F) :
    directSumRowEquiv B 1 = LinearEquiv.refl F (∀ i : Fin h, MatrixSeqAlg (B i)) := by
  ext x i <;> simp [directSumRowEquiv_def]
@[simp, grind =] theorem directSumRowEquiv_symm (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F)
    (G : GL (Fin h × (Fin m ⊕ Fin d)) F) :
    (directSumRowEquiv B G).symm = directSumRowEquiv B G⁻¹ := rfl

/-- Injectivity of `directSumRowEquiv B` on `GL`. -/
theorem directSumRowEquiv_injective (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F) :
    Function.Injective (directSumRowEquiv B) := fun G₁ G₂ hEq ↦ Units.ext <| Matrix.ext fun p q ↦ by
  have hv : ((directSumCoordEquiv B) ((directSumRowEquiv B G₁)
        ((directSumCoordEquiv B).symm (Pi.single p 1)))) q =
      ((directSumCoordEquiv B) ((directSumRowEquiv B G₂)
        ((directSumCoordEquiv B).symm (Pi.single p 1)))) q := by rw [hEq]
  simpa [directSumRowEquiv_def, Matrix.single_vecMul] using hv

/-- Every $F$-linear automorphism of $\prod_i \mathrm{MatrixSeqAlg}(B_i)$ arises from a unique
invertible matrix $G$ via `directSumRowEquiv B G`. -/
theorem existsUnique_directSumRowEquiv (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F)
    (e : (∀ i : Fin h, MatrixSeqAlg (B i)) ≃ₗ[F] (∀ i : Fin h, MatrixSeqAlg (B i))) :
    ∃! G : GL (Fin h × (Fin m ⊕ Fin d)) F, directSumRowEquiv B G = e := by
  let f := (directSumCoordEquiv B).symm.trans (e.trans (directSumCoordEquiv B))
  let mkM : ((Fin h × (Fin m ⊕ Fin d) → F) ≃ₗ[F] (Fin h × (Fin m ⊕ Fin d) → F)) →
      Matrix (Fin h × (Fin m ⊕ Fin d)) (Fin h × (Fin m ⊕ Fin d)) F :=
    fun g ↦ Matrix.of fun p q ↦ g (Pi.single p 1) q
  have hact : ∀ (g : (Fin h × (Fin m ⊕ Fin d) → F) ≃ₗ[F] (Fin h × (Fin m ⊕ Fin d) → F)) v,
      g v = v ᵥ* mkM g := fun g v ↦ by
    have hv : v = ∑ p, v p • Pi.single p (1 : F) := by ext q; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    ext q; simp [map_smul, Finset.sum_apply, Matrix.vecMul, dotProduct, mkM]
  have hmul : ∀ (g₁ g₂ : (Fin h × (Fin m ⊕ Fin d) → F) ≃ₗ[F] (Fin h × (Fin m ⊕ Fin d) → F)),
      (∀ v, g₂ (g₁ v) = v) → mkM g₁ * mkM g₂ = 1 := fun g₁ g₂ hg ↦ Matrix.ext fun p q ↦ by
    have h1 := congrFun (hg (Pi.single p 1)) q; rw [hact g₂, hact g₁, Matrix.vecMul_vecMul] at h1
    simpa [Matrix.single_vecMul, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  let G : GL (Fin h × (Fin m ⊕ Fin d)) F :=
    ⟨mkM f, mkM f.symm, hmul f f.symm f.symm_apply_apply, hmul f.symm f f.apply_symm_apply⟩
  have hG : directSumRowEquiv B G = e := LinearEquiv.ext fun x ↦
    (directSumCoordEquiv B).injective <| by
      change directSumCoordEquiv B ((directSumCoordEquiv B).symm
        (directSumCoordEquiv B x ᵥ* mkM f)) = f (directSumCoordEquiv B x)
      rw [LinearEquiv.apply_symm_apply, hact f]
  exact ⟨G, hG, fun G' hG' ↦ directSumRowEquiv_injective B (hG'.trans hG.symm)⟩

@[simp, grind =] theorem directSumRowEquiv_single_fst
    (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F) (G : GL (Fin h × (Fin m ⊕ Fin d)) F)
    (i j : Fin h) (u : MatrixSeqAlg (B i)) : (directSumRowEquiv B G (Pi.single i u) j).fst =
      u.fst ᵥ* dsBlockA G i j + u.snd ᵥ* dsBlockB21 G i j := by
  ext p; simp only [directSumRowEquiv_def, directSumCoordEquiv_symm_apply_fst, Matrix.vecMul,
    dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Pi.add_apply, dsBlockA_apply,
    dsBlockB21_apply]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

@[simp, grind =] theorem directSumRowEquiv_single_snd
    (B : Fin h → Fin d → Matrix (Fin m) (Fin m) F) (G : GL (Fin h × (Fin m ⊕ Fin d)) F)
    (i j : Fin h) (u : MatrixSeqAlg (B i)) : (directSumRowEquiv B G (Pi.single i u) j).snd =
      u.fst ᵥ* dsBlockC G i j + u.snd ᵥ* dsBlockD G i j := by
  ext q; simp only [directSumRowEquiv_def, directSumCoordEquiv_symm_apply_snd, Matrix.vecMul,
    dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, Pi.add_apply, dsBlockC_apply,
    dsBlockD_apply]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

/-- Exact general characterization of algebra automorphisms of
$\bigoplus_{i=1}^h \mathrm{MatrixSeqAlg}(B_i)$ for nondegenerate matrix sequences $B_i$. -/
theorem isMulHom_directSumRowEquiv_iff {B : Fin h → Fin d → Matrix (Fin m) (Fin m) F}
    (hB : ∀ i : Fin h, IsNondegenerateBilinMap (matrixSeqBilin (B i)))
    (G : GL (Fin h × (Fin m ⊕ Fin d)) F) :
    (∀ x y : ∀ i : Fin h, MatrixSeqAlg (B i),
      directSumRowEquiv B G (x * y) = directSumRowEquiv B G x * directSumRowEquiv B G y) ↔
      (∀ i j : Fin h, dsBlockB21 G i j = 0) ∧
      (∀ (i j : Fin h) (x₁ x₂ : Fin m → F), matrixSeqBilin (B i) x₁ x₂ ᵥ* dsBlockD G i j =
        matrixSeqBilin (B j) (x₁ ᵥ* dsBlockA G i j) (x₂ ᵥ* dsBlockA G i j)) ∧
      (∀ (i l j : Fin h), i ≠ l → ∀ (x₁ x₂ : Fin m → F),
        matrixSeqBilin (B j) (x₁ ᵥ* dsBlockA G i j) (x₂ ᵥ* dsBlockA G l j) = 0) := by
  constructor
  · intro hmul
    have hB21 : ∀ i j : Fin h, dsBlockB21 G i j = 0 := fun i j ↦ by
      have hann : ∀ w : Fin d → F, (directSumRowEquiv B G (Pi.single i ⟨0, w⟩) j).fst = 0 :=
        fun w ↦ hB j _ fun z ↦ by
          obtain ⟨u, hu⟩ := (directSumRowEquiv B G).surjective (Pi.single j ⟨z, 0⟩)
          have h0L : (Pi.single i (⟨0, w⟩ : MatrixSeqAlg (B i)) : ∀ k, MatrixSeqAlg (B k)) * u =
              0 := funext fun k ↦ by
            by_cases hki : k = i
            · subst hki; exact BilinProdAlg.ext rfl (by simp)
            · simp [Pi.single_eq_of_ne hki]
          have h0R : u * (Pi.single i (⟨0, w⟩ : MatrixSeqAlg (B i)) : ∀ k, MatrixSeqAlg (B k)) =
              0 := funext fun k ↦ by
            by_cases hki : k = i
            · subst hki; exact BilinProdAlg.ext rfl (by simp)
            · simp [Pi.single_eq_of_ne hki]
          have hL := congrFun (hmul (Pi.single i ⟨0, w⟩) u) j
          have hR := congrFun (hmul u (Pi.single i ⟨0, w⟩)) j
          rw [h0L, map_zero, Pi.zero_apply, Pi.mul_apply, hu, Pi.single_eq_same] at hL
          rw [h0R, map_zero, Pi.zero_apply, Pi.mul_apply, hu, Pi.single_eq_same] at hR
          exact ⟨congrArg BilinProdAlg.snd hL.symm, congrArg BilinProdAlg.snd hR.symm⟩
      ext p q
      simpa [Matrix.zero_vecMul, Matrix.single_vecMul] using congrFun (hann (Pi.single p 1)) q
    obtain ⟨hhom, horth⟩ :=
      (isMulHom_pi_iff_block_hom_and_orthog (directSumRowEquiv B G).toLinearMap).mp hmul
    refine ⟨hB21, fun i j x₁ x₂ ↦ ?_, fun i l j hil x₁ x₂ ↦ ?_⟩
    · simpa [hB21, Matrix.zero_vecMul, Matrix.vecMul_zero] using
        congrArg BilinProdAlg.snd (hhom i j ⟨x₁, 0⟩ ⟨x₂, 0⟩)
    · simpa [hB21, Matrix.zero_vecMul, Matrix.vecMul_zero] using
        congrArg BilinProdAlg.snd (horth i l j hil ⟨x₁, 0⟩ ⟨x₂, 0⟩)
  · rintro ⟨hB21, hhom, horth⟩
    refine (isMulHom_pi_iff_block_hom_and_orthog (directSumRowEquiv B G).toLinearMap).mpr
      ⟨fun i j u v ↦ BilinProdAlg.ext (by simp [hB21]) (by simp [hB21, hhom i j u.fst v.fst]),
       fun i l j hil u v ↦ BilinProdAlg.ext rfl (by simp [hB21, horth i l j hil u.fst v.fst])⟩

end DirectSumRowAction

section ShuffleAndConj

/-- Conjugation by $\beta \in \mathrm{GL}(S)$ transports automorphisms of `A` to `A.conjBy β`. -/
theorem BinaryAltAlgStr.mem_autBinaryAltAlg_conjBy_iff {S : Type*} [AddCommGroup S]
    [Module (ZMod 2) S] (β : S ≃ₗ[ZMod 2] S) (A : BinaryAltAlgStr S) (f : Equiv.Perm S) :
    β.toEquiv.symm * f * β.toEquiv ∈ autBinaryAltAlg (A.conjBy β) ↔ f ∈ autBinaryAltAlg A := by
  simp only [mem_autBinaryAltAlg_iff, BinaryAltAlgStr.conjBy_mul, Equiv.Perm.mul_apply]
  refine ⟨fun ⟨hadd, hsmul, hmul⟩ ↦ ⟨fun x y ↦ ?_, fun δ x ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hadd, hsmul, hmul⟩ ↦ ⟨fun x y ↦ by simp [map_add, hadd],
      fun δ x ↦ by simp [map_smul, hsmul], fun x y ↦ by simp [hmul, β.apply_symm_apply]⟩⟩
  · exact β.symm.injective (by simpa [map_add, β.apply_symm_apply] using hadd (β.symm x) (β.symm y))
  · exact β.symm.injective (by simpa [map_smul, β.apply_symm_apply] using hsmul δ (β.symm x))
  · exact β.symm.injective (by simpa [β.apply_symm_apply] using hmul (β.symm x) (β.symm y))

/-- Whenever `dsBlockB21 G i j = 0`, `dsBlock G i j` is invertible iff `dsBlockA G i j` and
`dsBlockD G i j` are both invertible. -/
theorem isUnit_dsBlock_iff_of_dsBlockB21_eq_zero {R : Type*} [CommRing R] {h m d : ℕ}
    {G : GL (Fin h × (Fin m ⊕ Fin d)) R} {i j : Fin h} (h0 : dsBlockB21 G i j = 0) :
    IsUnit (dsBlock G i j) ↔ IsUnit (dsBlockA G i j) ∧ IsUnit (dsBlockD G i j) := by
  rw [dsBlock_eq_fromBlocks, h0, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁,
    IsUnit.mul_iff, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det]

/-- Whenever `∀ i j, dsBlockB21 G i j = 0`, both `dsGlobalA G` and `dsGlobalD G` are invertible. -/
theorem isUnit_dsGlobalA_and_dsGlobalD_of_dsBlockB21_eq_zero {R : Type*} [CommRing R] {h m d : ℕ}
    {G : GL (Fin h × (Fin m ⊕ Fin d)) R} (hB21 : ∀ i j : Fin h, dsBlockB21 G i j = 0) :
    IsUnit (dsGlobalA G) ∧ IsUnit (dsGlobalD G) :=
  (isUnit_iff_isUnit_dsGlobalA_and_dsGlobalD_of_zero fun i j p q ↦ by
    simpa using congrFun (congrFun (hB21 i j) p) q).mp G.isUnit

/-- Any multiplication-preserving `directSumRowEquiv B G` has `dsGlobalA G` and `dsGlobalD G`
invertible. -/
theorem isUnit_dsGlobalA_and_dsGlobalD_of_isMulHom {F : Type*} [Field F] {h m d : ℕ}
    {B : Fin h → Fin d → Matrix (Fin m) (Fin m) F}
    (hB : ∀ i : Fin h, IsNondegenerateBilinMap (matrixSeqBilin (B i)))
    {G : GL (Fin h × (Fin m ⊕ Fin d)) F}
    (hmul : ∀ x y : ∀ i : Fin h, MatrixSeqAlg (B i),
      directSumRowEquiv B G (x * y) = directSumRowEquiv B G x * directSumRowEquiv B G y) :
    IsUnit (dsGlobalA G) ∧ IsUnit (dsGlobalD G) :=
  isUnit_dsGlobalA_and_dsGlobalD_of_dsBlockB21_eq_zero
    ((isMulHom_directSumRowEquiv_iff hB G).mp hmul).1

end ShuffleAndConj

end Papers.arxiv_2404_09315
