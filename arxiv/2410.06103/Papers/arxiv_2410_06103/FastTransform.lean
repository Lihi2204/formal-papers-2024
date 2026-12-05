module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Rumyantsev, "Fast matrix
   representation for Clifford algebras", arXiv:2410.06103, https://arxiv.org/abs/2410.06103.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Fin.Basic
public import Papers.arxiv_2410_06103.SplitAlgebra

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Matrix Representation for Split Clifford Algebras and Complexity

Formalization of Sections 2.2 and 2.3 (including Figures `\ref{fig:clifft}` and
`\ref{fig:iclifft}` and Lemma `\ref{thm:symmetry}`) of Gleb Rumyantsev, *"Fast matrix
representation for Clifford algebras"* (`arXiv:2410.06103`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_06103.blockIndexEquiv`, `Papers.arxiv_2410_06103.assembleBlocks`,
  `Papers.arxiv_2410_06103.block00`, `Papers.arxiv_2410_06103.block01`,
  `Papers.arxiv_2410_06103.block10`, `Papers.arxiv_2410_06103.block11`:
  MSB block indexing `Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1))` and `2 × 2` quadrant block
  assembly/extraction on `2 ^ (n + 1) × 2 ^ (n + 1)` matrices.
- `Papers.arxiv_2410_06103.splitCliffordZeroEquiv`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv`:
  the base algebra equivalence `Cl(0, 0) ≃ₐ[R] R` and recursive `R`-algebra isomorphism
  `Cl(n, n) ≃ₐ[R] M_{2^n}(R)` whenever `2` is invertible in `R`.
- `Papers.arxiv_2410_06103.quarterArrayEquiv`,
  `Papers.arxiv_2410_06103.assembleQuarterArrays`, `Papers.arxiv_2410_06103.quarter00`,
  `Papers.arxiv_2410_06103.quarter01`, `Papers.arxiv_2410_06103.quarter10`,
  `Papers.arxiv_2410_06103.quarter11`, `Papers.arxiv_2410_06103.arrayParityFlip`,
  `Papers.arxiv_2410_06103.clifftArray`, `Papers.arxiv_2410_06103.iclifftArray`,
  `Papers.arxiv_2410_06103.splitCliffordCoeffEquiv`:
  direct coefficient-array forward and inverse fast Clifford butterfly algorithms
  `clifftArray` and `iclifftArray`, mutual invertibility (`iclifftArray_clifftArray`,
  `clifftArray_iclifftArray`), agreement with `fastMatrixEquiv`
  (`clifftArray_eq_fastMatrixEquiv`), and multiplicative homomorphism property
  (`clifftArray_mul`).
- `Papers.arxiv_2410_06103.fastMatrixEquiv_posGen_transpose`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_negGen_transpose`,
  `Papers.arxiv_2410_06103.isSymm_fastMatrixEquiv_posGen`:
  symmetry of `F_n(e_k)` and antisymmetry of `F_n(ẽ_k)` for all `0 ≤ k < n`.
- `Papers.arxiv_2410_06103.clifftAddSubCount`,
  `Papers.arxiv_2410_06103.clifftParityFlipCount`,
  `Papers.arxiv_2410_06103.clifftRecursiveCount`, `Papers.arxiv_2410_06103.clifftOpCount`,
  `Papers.arxiv_2410_06103.iclifftOpCount`:
  recurrence `C_{n+1} = 6 · 4^n + 4 C_n`, closed form `C_n = (3/2) · n · 4^n`, asymptotic
  equivalence `C_{n+1} ~ 6 · n · 4^n`, big-O bounds `C_n = O(n · 4^n) = O(log(4^n) · 4^n)`,
  and equality with the inverse transform operation count.

## Source correspondence

- Section 2.2 (`clifft.tex`, lines 201–219): `splitCliffordZeroEquiv`, `fastMatrixEquiv`,
  `fastMatrixEquiv_zero_apply`, `fastMatrixEquiv_succ_apply`, `fastMatrixEquiv_bladeQuarter`.
- Figure `\ref{fig:clifft}` (`clifft.tex`, lines 222–282): `quarterArrayEquiv`,
  `assembleQuarterArrays`, `arrayParityFlip`, `clifftArray`, `clifftArray_eq_fastMatrixEquiv`,
  `clifftArray_mul`.
- Figure `\ref{fig:iclifft}` (`clifft.tex`, lines 288–358): `iclifftArray`,
  `iclifftArray_clifftArray`, `clifftArray_iclifftArray`, `iclifftArray_eq_fastMatrixEquiv_symm`.
- Lemma `\ref{thm:symmetry}` (`clifft.tex`, lines 360–396): `fastMatrixEquiv_posGen_transpose`,
  `fastMatrixEquiv_negGen_transpose`, `isSymm_fastMatrixEquiv_posGen`.
- Section 2.3 (`clifft.tex`, lines 399–420): `clifftAddSubCount`, `clifftParityFlipCount`,
  `clifftRecursiveCount`, `clifftOpCount`, `clifftOpCount_succ_decomposition`,
  `clifftOpCount_eq_mul`, `clifftOpCount_succ_eq`, `clifftOpCount_real_eq`,
  `clifftOpCount_isEquivalent`, `clifftOpCount_isBigO`, `clifftOpCount_isBigO_log`,
  `iclifftOpCount`, `iclifftOpCount_eq_clifftOpCount`.

## Formalization Notes

- Proof of Lemma `\ref{thm:symmetry}` (`clifft.tex`, lines 372–395): for `0 ≤ j < k - 1`, the
  bottom-right diagonal block of `F_k(e_j)` and `F_k(ẽ_j)` is `F_{k-1}(α(e_j)) = -F_{k-1}(e_j)`
  and `F_{k-1}(α(ẽ_j)) = -F_{k-1}(ẽ_j)` by equation (6) (lines 212–215), rather than
  `+F_{k-1}(e_j)` and `+F_{k-1}(ẽ_j)`. Since negation preserves symmetry and antisymmetry,
  Lemma `\ref{thm:symmetry}` itself holds as stated.
-/

@[expose] public section

namespace Papers.arxiv_2410_06103

open scoped Matrix

/-! ### 1. Quadrant block assembly and splitting helpers -/

section BlockMatrix

/-- Canonical MSB block index equivalence `Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1))`. -/
def blockIndexEquiv (n : ℕ) : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv

/-- Defining formula for `blockIndexEquiv`. -/
theorem blockIndexEquiv_def (n : ℕ) :
    blockIndexEquiv n = finProdFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv := rfl

/-- Underlying natural number value of `blockIndexEquiv n (i, r)`. -/
@[simp]
theorem val_blockIndexEquiv (n : ℕ) (i : Fin 2) (r : Fin (2 ^ n)) :
    (blockIndexEquiv n (i, r) : ℕ) = (r : ℕ) + 2 ^ n * (i : ℕ) := rfl

/-- `blockIndexEquiv n` sends `(0, r)` to the lower half `Fin.castAdd (2 ^ n) r`. -/
@[simp]
theorem blockIndexEquiv_zero (n : ℕ) (r : Fin (2 ^ n)) :
    blockIndexEquiv n (0, r) = Fin.cast (by ring) (Fin.castAdd (2 ^ n) r) := by
  ext; simp

/-- `blockIndexEquiv n` sends `(1, r)` to the upper half `Fin.addNat r (2 ^ n)`. -/
@[simp]
theorem blockIndexEquiv_one (n : ℕ) (r : Fin (2 ^ n)) :
    blockIndexEquiv n (1, r) = Fin.cast (by ring) (Fin.addNat r (2 ^ n)) := by
  ext; simp

/-- First coordinate of `(blockIndexEquiv n).symm i`. -/
@[simp]
theorem blockIndexEquiv_symm_fst (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    ((blockIndexEquiv n).symm i).1 =
      ⟨(i : ℕ) / 2 ^ n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (pow_succ 2 n))⟩ := rfl

/-- Second coordinate of `(blockIndexEquiv n).symm i`. -/
@[simp]
theorem blockIndexEquiv_symm_snd (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    ((blockIndexEquiv n).symm i).2 = ⟨(i : ℕ) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ := rfl

/-- Inverse of `blockIndexEquiv n` on `Fin.cast _ (Fin.castAdd (2 ^ n) r)`. -/
@[simp]
theorem blockIndexEquiv_symm_castAdd (n : ℕ) (r : Fin (2 ^ n)) :
    (blockIndexEquiv n).symm (Fin.cast (by ring) (Fin.castAdd (2 ^ n) r)) = (0, r) := by
  rw [← blockIndexEquiv_zero, Equiv.symm_apply_apply]

/-- Inverse of `blockIndexEquiv n` on `Fin.cast _ (Fin.addNat r (2 ^ n))`. -/
@[simp]
theorem blockIndexEquiv_symm_natAdd (n : ℕ) (r : Fin (2 ^ n)) :
    (blockIndexEquiv n).symm (Fin.cast (by ring) (Fin.addNat r (2 ^ n))) = (1, r) := by
  rw [← blockIndexEquiv_one, Equiv.symm_apply_apply]

/-- Assemble four `2 ^ n × 2 ^ n` quadrant blocks into a `2 ^ (n + 1) × 2 ^ (n + 1)` matrix. -/
def assembleBlocks (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R :=
  Matrix.reindex (blockIndexEquiv n) (blockIndexEquiv n)
    (Matrix.comp (Fin 2) (Fin 2) (Fin (2 ^ n)) (Fin (2 ^ n)) R
      (Matrix.of (m := Fin 2) (n := Fin 2) ![![B00, B01], ![B10, B11]]))

/-- Defining formula for `assembleBlocks`. -/
theorem assembleBlocks_def (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    assembleBlocks R B00 B01 B10 B11 =
      Matrix.reindex (blockIndexEquiv n) (blockIndexEquiv n)
        (Matrix.comp (Fin 2) (Fin 2) (Fin (2 ^ n)) (Fin (2 ^ n)) R
          (Matrix.of (m := Fin 2) (n := Fin 2) ![![B00, B01], ![B10, B11]])) := rfl

/-- Entry of `assembleBlocks` at `(blockIndexEquiv n (i, r), blockIndexEquiv n (j, c))`. -/
@[simp]
theorem assembleBlocks_apply_blockIndexEquiv (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (i j : Fin 2) (r c : Fin (2 ^ n)) :
    assembleBlocks R B00 B01 B10 B11 (blockIndexEquiv n (i, r)) (blockIndexEquiv n (j, c)) =
      (Matrix.of (m := Fin 2) (n := Fin 2) ![![B00, B01], ![B10, B11]]) i j r c := by
  simp [assembleBlocks_def]

private lemma cast_castAdd_eq_blockIndexEquiv_zero (n : ℕ) (r : Fin (2 ^ n))
    (h : 2 ^ n + 2 ^ n = 2 ^ (n + 1)) :
    Fin.cast h (Fin.castAdd (2 ^ n) r) = blockIndexEquiv n (0, r) :=
  Fin.ext (by simp)

private lemma cast_addNat_eq_blockIndexEquiv_one (n : ℕ) (r : Fin (2 ^ n))
    (h : 2 ^ n + 2 ^ n = 2 ^ (n + 1)) :
    Fin.cast h (Fin.addNat r (2 ^ n)) = blockIndexEquiv n (1, r) :=
  Fin.ext (by simp)

/-- Top-left `(0, 0)` block entry evaluation of `assembleBlocks`. -/
@[simp]
theorem assembleBlocks_zero_zero (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (r c : Fin (2 ^ n)) :
    assembleBlocks R B00 B01 B10 B11
      (Fin.cast (by ring) (Fin.castAdd (2 ^ n) r))
      (Fin.cast (by ring) (Fin.castAdd (2 ^ n) c)) = B00 r c := by
  rw [cast_castAdd_eq_blockIndexEquiv_zero, cast_castAdd_eq_blockIndexEquiv_zero,
    assembleBlocks_apply_blockIndexEquiv]
  rfl

/-- Top-right `(0, 1)` block entry evaluation of `assembleBlocks`. -/
@[simp]
theorem assembleBlocks_zero_one (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (r c : Fin (2 ^ n)) :
    assembleBlocks R B00 B01 B10 B11
      (Fin.cast (by ring) (Fin.castAdd (2 ^ n) r))
      (Fin.cast (by ring) (Fin.addNat c (2 ^ n))) = B01 r c := by
  rw [cast_castAdd_eq_blockIndexEquiv_zero, cast_addNat_eq_blockIndexEquiv_one,
    assembleBlocks_apply_blockIndexEquiv]
  rfl

/-- Bottom-left `(1, 0)` block entry evaluation of `assembleBlocks`. -/
@[simp]
theorem assembleBlocks_one_zero (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (r c : Fin (2 ^ n)) :
    assembleBlocks R B00 B01 B10 B11
      (Fin.cast (by ring) (Fin.addNat r (2 ^ n)))
      (Fin.cast (by ring) (Fin.castAdd (2 ^ n) c)) = B10 r c := by
  rw [cast_addNat_eq_blockIndexEquiv_one, cast_castAdd_eq_blockIndexEquiv_zero,
    assembleBlocks_apply_blockIndexEquiv]
  rfl

/-- Bottom-right `(1, 1)` block entry evaluation of `assembleBlocks`. -/
@[simp]
theorem assembleBlocks_one_one (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (r c : Fin (2 ^ n)) :
    assembleBlocks R B00 B01 B10 B11
      (Fin.cast (by ring) (Fin.addNat r (2 ^ n)))
      (Fin.cast (by ring) (Fin.addNat c (2 ^ n))) = B11 r c := by
  rw [cast_addNat_eq_blockIndexEquiv_one, cast_addNat_eq_blockIndexEquiv_one,
    assembleBlocks_apply_blockIndexEquiv]
  rfl

/-- Top-left `2 ^ n × 2 ^ n` quadrant block of a `2 ^ (n + 1) × 2 ^ (n + 1)` matrix. -/
def block00 {R : Type*} {n : ℕ} (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  Matrix.of fun r c ↦ M (blockIndexEquiv n (0, r)) (blockIndexEquiv n (0, c))

/-- Top-right `2 ^ n × 2 ^ n` quadrant block of a `2 ^ (n + 1) × 2 ^ (n + 1)` matrix. -/
def block01 {R : Type*} {n : ℕ} (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  Matrix.of fun r c ↦ M (blockIndexEquiv n (0, r)) (blockIndexEquiv n (1, c))

/-- Bottom-left `2 ^ n × 2 ^ n` quadrant block of a `2 ^ (n + 1) × 2 ^ (n + 1)` matrix. -/
def block10 {R : Type*} {n : ℕ} (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  Matrix.of fun r c ↦ M (blockIndexEquiv n (1, r)) (blockIndexEquiv n (0, c))

/-- Bottom-right `2 ^ n × 2 ^ n` quadrant block of a `2 ^ (n + 1) × 2 ^ (n + 1)` matrix. -/
def block11 {R : Type*} {n : ℕ} (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  Matrix.of fun r c ↦ M (blockIndexEquiv n (1, r)) (blockIndexEquiv n (1, c))

/-- Defining formula for `block00`. -/
theorem block00_def {R : Type*} {n : ℕ} (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block00 M = Matrix.of fun r c ↦ M (blockIndexEquiv n (0, r)) (blockIndexEquiv n (0, c)) := rfl

/-- Defining formula for `block01`. -/
theorem block01_def {R : Type*} {n : ℕ} (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block01 M = Matrix.of fun r c ↦ M (blockIndexEquiv n (0, r)) (blockIndexEquiv n (1, c)) := rfl

/-- Defining formula for `block10`. -/
theorem block10_def {R : Type*} {n : ℕ} (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block10 M = Matrix.of fun r c ↦ M (blockIndexEquiv n (1, r)) (blockIndexEquiv n (0, c)) := rfl

/-- Defining formula for `block11`. -/
theorem block11_def {R : Type*} {n : ℕ} (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block11 M = Matrix.of fun r c ↦ M (blockIndexEquiv n (1, r)) (blockIndexEquiv n (1, c)) := rfl

@[simp] theorem block00_apply {R : Type*} {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) (r c : Fin (2 ^ n)) :
    block00 M r c = M (blockIndexEquiv n (0, r)) (blockIndexEquiv n (0, c)) := rfl
@[simp] theorem block01_apply {R : Type*} {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) (r c : Fin (2 ^ n)) :
    block01 M r c = M (blockIndexEquiv n (0, r)) (blockIndexEquiv n (1, c)) := rfl
@[simp] theorem block10_apply {R : Type*} {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) (r c : Fin (2 ^ n)) :
    block10 M r c = M (blockIndexEquiv n (1, r)) (blockIndexEquiv n (0, c)) := rfl
@[simp] theorem block11_apply {R : Type*} {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) (r c : Fin (2 ^ n)) :
    block11 M r c = M (blockIndexEquiv n (1, r)) (blockIndexEquiv n (1, c)) := rfl

@[simp] theorem block00_assembleBlocks (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    block00 (assembleBlocks R B00 B01 B10 B11) = B00 := by
  ext r c; simp only [block00_apply, assembleBlocks_apply_blockIndexEquiv]; rfl
@[simp] theorem block01_assembleBlocks (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    block01 (assembleBlocks R B00 B01 B10 B11) = B01 := by
  ext r c; simp only [block01_apply, assembleBlocks_apply_blockIndexEquiv]; rfl
@[simp] theorem block10_assembleBlocks (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    block10 (assembleBlocks R B00 B01 B10 B11) = B10 := by
  ext r c; simp only [block10_apply, assembleBlocks_apply_blockIndexEquiv]; rfl
@[simp] theorem block11_assembleBlocks (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    block11 (assembleBlocks R B00 B01 B10 B11) = B11 := by
  ext r c; simp only [block11_apply, assembleBlocks_apply_blockIndexEquiv]; rfl

/-- Reassembling the four quadrant blocks of `M` reconstructs `M`. -/
@[simp]
theorem assembleBlocks_block (R : Type*) {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    assembleBlocks R (block00 M) (block01 M) (block10 M) (block11 M) = M := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (blockIndexEquiv n).surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (blockIndexEquiv n).surjective j
  fin_cases i₁ <;> fin_cases j₁ <;>
    simp only [assembleBlocks_apply_blockIndexEquiv] <;> rfl

/-- Extensionality for `2 ^ (n + 1) × 2 ^ (n + 1)` matrices via their four
`2 ^ n × 2 ^ n` blocks. -/
theorem assembleBlocks_ext {R : Type*} {n : ℕ}
    {M N : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R}
    (h00 : block00 M = block00 N) (h01 : block01 M = block01 N)
    (h10 : block10 M = block10 N) (h11 : block11 M = block11 N) : M = N := by
  rw [← assembleBlocks_block R M, ← assembleBlocks_block R N, h00, h01, h10, h11]

@[simp] theorem block00_add {R : Type*} [Add R] {n : ℕ}
    (M N : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block00 (M + N) = block00 M + block00 N := rfl
@[simp] theorem block01_add {R : Type*} [Add R] {n : ℕ}
    (M N : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block01 (M + N) = block01 M + block01 N := rfl
@[simp] theorem block10_add {R : Type*} [Add R] {n : ℕ}
    (M N : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block10 (M + N) = block10 M + block10 N := rfl
@[simp] theorem block11_add {R : Type*} [Add R] {n : ℕ}
    (M N : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block11 (M + N) = block11 M + block11 N := rfl

@[simp] theorem block00_sub {R : Type*} [Sub R] {n : ℕ}
    (M N : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block00 (M - N) = block00 M - block00 N := rfl
@[simp] theorem block01_sub {R : Type*} [Sub R] {n : ℕ}
    (M N : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block01 (M - N) = block01 M - block01 N := rfl
@[simp] theorem block10_sub {R : Type*} [Sub R] {n : ℕ}
    (M N : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block10 (M - N) = block10 M - block10 N := rfl
@[simp] theorem block11_sub {R : Type*} [Sub R] {n : ℕ}
    (M N : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block11 (M - N) = block11 M - block11 N := rfl

@[simp] theorem block00_neg {R : Type*} [Neg R] {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) : block00 (-M) = -block00 M := rfl
@[simp] theorem block01_neg {R : Type*} [Neg R] {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) : block01 (-M) = -block01 M := rfl
@[simp] theorem block10_neg {R : Type*} [Neg R] {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) : block10 (-M) = -block10 M := rfl
@[simp] theorem block11_neg {R : Type*} [Neg R] {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) : block11 (-M) = -block11 M := rfl

@[simp] theorem block00_smul {S R : Type*} [SMul S R] {n : ℕ} (s : S)
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block00 (s • M) = s • block00 M := rfl
@[simp] theorem block01_smul {S R : Type*} [SMul S R] {n : ℕ} (s : S)
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block01 (s • M) = s • block01 M := rfl
@[simp] theorem block10_smul {S R : Type*} [SMul S R] {n : ℕ} (s : S)
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block10 (s • M) = s • block10 M := rfl
@[simp] theorem block11_smul {S R : Type*} [SMul S R] {n : ℕ} (s : S)
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    block11 (s • M) = s • block11 M := rfl

@[simp] theorem block00_zero {R : Type*} [Zero R] {n : ℕ} :
    block00 (0 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) = 0 := rfl
@[simp] theorem block01_zero {R : Type*} [Zero R] {n : ℕ} :
    block01 (0 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) = 0 := rfl
@[simp] theorem block10_zero {R : Type*} [Zero R] {n : ℕ} :
    block10 (0 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) = 0 := rfl
@[simp] theorem block11_zero {R : Type*} [Zero R] {n : ℕ} :
    block11 (0 : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) = 0 := rfl

@[simp] theorem block00_transpose {R : Type*} {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) : block00 Mᵀ = (block00 M)ᵀ := rfl
@[simp] theorem block01_transpose {R : Type*} {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) : block01 Mᵀ = (block10 M)ᵀ := rfl
@[simp] theorem block10_transpose {R : Type*} {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) : block10 Mᵀ = (block01 M)ᵀ := rfl
@[simp] theorem block11_transpose {R : Type*} {n : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) : block11 Mᵀ = (block11 M)ᵀ := rfl

/-- Addition distributes over `assembleBlocks`. -/
@[simp]
theorem assembleBlocks_add (R : Type*) [Add R] {n : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    assembleBlocks R A00 A01 A10 A11 + assembleBlocks R B00 B01 B10 B11 =
      assembleBlocks R (A00 + B00) (A01 + B01) (A10 + B10) (A11 + B11) := by
  apply assembleBlocks_ext <;> simp

/-- Subtraction distributes over `assembleBlocks`. -/
@[simp]
theorem assembleBlocks_sub (R : Type*) [Sub R] {n : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    assembleBlocks R A00 A01 A10 A11 - assembleBlocks R B00 B01 B10 B11 =
      assembleBlocks R (A00 - B00) (A01 - B01) (A10 - B10) (A11 - B11) := by
  apply assembleBlocks_ext <;> simp

/-- Negation distributes over `assembleBlocks`. -/
@[simp]
theorem assembleBlocks_neg (R : Type*) [Neg R] {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    -assembleBlocks R B00 B01 B10 B11 = assembleBlocks R (-B00) (-B01) (-B10) (-B11) := by
  apply assembleBlocks_ext <;> simp

/-- Scalar multiplication distributes over `assembleBlocks`. -/
@[simp]
theorem assembleBlocks_smul {S : Type*} (R : Type*) [SMul S R] {n : ℕ}
    (s : S) (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    s • assembleBlocks R B00 B01 B10 B11 =
      assembleBlocks R (s • B00) (s • B01) (s • B10) (s • B11) := by
  apply assembleBlocks_ext <;> simp

/-- Assembling four zero blocks yields the zero matrix. -/
@[simp]
theorem assembleBlocks_zero (R : Type*) [Zero R] {n : ℕ} :
    assembleBlocks R (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) 0 0 0 = 0 := by
  apply assembleBlocks_ext <;> simp

/-- Assembling identity diagonal blocks yields the identity matrix. -/
@[simp]
theorem assembleBlocks_one (R : Type*) [Semiring R] {n : ℕ} :
    assembleBlocks R (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) 0 0 1 = 1 := by
  rw [assembleBlocks_def, ← Matrix.coe_reindexRingEquiv, ← Matrix.compRingEquiv_apply]
  have h1 : (Matrix.of (m := Fin 2) (n := Fin 2)
      ![![(1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R), 0], ![0, 1]]) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h1, map_one, map_one]

/-- Block matrix multiplication law for `assembleBlocks`. -/
@[simp]
theorem assembleBlocks_mul (R : Type*) [Semiring R] {n : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    assembleBlocks R A00 A01 A10 A11 * assembleBlocks R B00 B01 B10 B11 =
      assembleBlocks R
        (A00 * B00 + A01 * B10) (A00 * B01 + A01 * B11)
        (A10 * B00 + A11 * B10) (A10 * B01 + A11 * B11) := by
  simp only [assembleBlocks_def, ← Matrix.coe_reindexRingEquiv, ← Matrix.compRingEquiv_apply,
    ← map_mul]
  congr 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Transpose of a block-assembled matrix swaps off-diagonal blocks and transposes each block. -/
@[simp]
theorem assembleBlocks_transpose (R : Type*) {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    (assembleBlocks R B00 B01 B10 B11)ᵀ = assembleBlocks R B00ᵀ B10ᵀ B01ᵀ B11ᵀ := by
  apply assembleBlocks_ext <;> simp

end BlockMatrix

/-! ### 2. Base isomorphism `Cl(0, 0) ≃ₐ[R] M₁(R)` and recursive `fastMatrixEquiv` -/

noncomputable section

section BaseZero

variable (R : Type*) [CommRing R]

private lemma fin_zero_add_zero_fun_eq_zero (v : Fin (0 + 0) → R) : v = 0 :=
  funext fun i ↦ False.elim (by have hi := i.isLt; omega)

/-- Base `R`-algebra equivalence `SplitClifford R 0 0 ≃ₐ[R] R`. -/
def splitCliffordZeroEquiv : SplitClifford R 0 0 ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom
    (CliffordAlgebra.lift (splitForm R 0 0) ⟨0, fun v ↦ by
      rw [fin_zero_add_zero_fun_eq_zero R v]; simp⟩)
    (Algebra.ofId R (SplitClifford R 0 0))
    (AlgHom.ext fun r ↦ by simp)
    (CliffordAlgebra.hom_ext (LinearMap.ext fun v ↦ by
      rw [fin_zero_add_zero_fun_eq_zero R v]; simp))

/-- Defining formula for `splitCliffordZeroEquiv`. -/
theorem splitCliffordZeroEquiv_def :
    splitCliffordZeroEquiv R =
      AlgEquiv.ofAlgHom
        (CliffordAlgebra.lift (splitForm R 0 0) ⟨0, fun v ↦ by
          rw [fin_zero_add_zero_fun_eq_zero R v]; simp⟩)
        (Algebra.ofId R (SplitClifford R 0 0))
        (AlgHom.ext fun r ↦ by simp)
        (CliffordAlgebra.hom_ext (LinearMap.ext fun v ↦ by
          rw [fin_zero_add_zero_fun_eq_zero R v]; simp)) := rfl

/-- `splitCliffordZeroEquiv R` sends `algebraMap R _ r` to `r`. -/
theorem splitCliffordZeroEquiv_algebraMap (r : R) :
    splitCliffordZeroEquiv R (algebraMap R (SplitClifford R 0 0) r) = r :=
  AlgEquiv.commutes (splitCliffordZeroEquiv R) r

/-- Inverse of `splitCliffordZeroEquiv R` sends `r` to `algebraMap R _ r`. -/
@[simp]
theorem splitCliffordZeroEquiv_symm_apply (r : R) :
    (splitCliffordZeroEquiv R).symm r = algebraMap R (SplitClifford R 0 0) r := rfl

/-- `splitCliffordZeroEquiv R` vanishes on every generator `ι (splitForm R 0 0) v`. -/
@[simp]
theorem splitCliffordZeroEquiv_ι (v : Fin (0 + 0) → R) :
    splitCliffordZeroEquiv R (CliffordAlgebra.ι (splitForm R 0 0) v) = 0 := by
  rw [fin_zero_add_zero_fun_eq_zero R v]; simp

/-- Every element of `SplitClifford R 0 0` is the scalar `algebraMap` of its image under
`splitCliffordZeroEquiv R`. -/
theorem splitCliffordZero_eq_algebraMap (a : SplitClifford R 0 0) :
    a = algebraMap R (SplitClifford R 0 0) (splitCliffordZeroEquiv R a) :=
  ((splitCliffordZeroEquiv R).symm_apply_apply a).symm

end BaseZero

section RecursiveEquiv

/-- Recursive `R`-algebra isomorphism
`SplitClifford R n n ≃ₐ[R] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R` whenever `2` is invertible. -/
def fastMatrixEquiv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (n : ℕ) → SplitClifford R n n ≃ₐ[R] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R
  | 0 =>
    (splitCliffordZeroEquiv R).trans
      { toFun := fun r ↦ Matrix.of fun _ _ ↦ r
        invFun := fun M ↦ M 0 0
        left_inv := fun _ ↦ rfl
        right_inv := fun M ↦ by
          ext i j
          have hi : i = 0 := Fin.ext (by omega)
          have hj : j = 0 := Fin.ext (by omega)
          subst hi hj; rfl
        map_mul' := fun r s ↦ by
          ext i j
          have hi : i = 0 := Fin.ext (by omega)
          have hj : j = 0 := Fin.ext (by omega)
          subst hi hj; simp [Matrix.mul_apply]
        map_add' := fun _ _ ↦ rfl
        commutes' := fun r ↦ by
          ext i j
          have hi : i = 0 := Fin.ext (by omega)
          have hj : j = 0 := Fin.ext (by omega)
          subst hi hj; simp [Matrix.algebraMap_matrix_apply] }
  | n + 1 =>
    (stepMatrixEquiv R n n).trans <|
      (AlgEquiv.mapMatrix (fastMatrixEquiv R n)).trans <|
        (Matrix.compAlgEquiv (Fin 2) (Fin (2 ^ n)) R R).trans <|
          Matrix.reindexAlgEquiv R R (blockIndexEquiv n)

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- Recursive step definition of `fastMatrixEquiv R (n + 1)`. -/
theorem fastMatrixEquiv_succ (n : ℕ) :
    fastMatrixEquiv R (n + 1) =
      (stepMatrixEquiv R n n).trans
        ((AlgEquiv.mapMatrix (fastMatrixEquiv R n)).trans
          ((Matrix.compAlgEquiv (Fin 2) (Fin (2 ^ n)) R R).trans
            (Matrix.reindexAlgEquiv R R (blockIndexEquiv n)))) := rfl

/-- Evaluation of `fastMatrixEquiv R 0` on `a : SplitClifford R 0 0`. -/
theorem fastMatrixEquiv_zero_apply (a : SplitClifford R 0 0) :
    fastMatrixEquiv R 0 a = Matrix.of fun _ _ ↦ splitCliffordZeroEquiv R a := rfl

/-- Evaluation of `(fastMatrixEquiv R 0).symm` on a `1 × 1` matrix. -/
theorem fastMatrixEquiv_zero_symm_apply (M : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) R) :
    (fastMatrixEquiv R 0).symm M = algebraMap R (SplitClifford R 0 0) (M 0 0) := rfl

/-- Entry evaluation of `fastMatrixEquiv R 0 (algebraMap R _ r)`. -/
theorem fastMatrixEquiv_zero_algebraMap_entry (r : R) :
    (fastMatrixEquiv R 0 (algebraMap R (SplitClifford R 0 0) r)) 0 0 = r := by
  rw [fastMatrixEquiv_zero_apply, splitCliffordZeroEquiv_algebraMap]
  rfl

/-- Recursive block decomposition of `fastMatrixEquiv R (n + 1) x`. -/
theorem fastMatrixEquiv_succ_apply (n : ℕ) (x : SplitClifford R (n + 1) (n + 1)) :
    fastMatrixEquiv R (n + 1) x =
      assembleBlocks R
        (fastMatrixEquiv R n (stepMatrixEquiv R n n x 0 0))
        (fastMatrixEquiv R n (stepMatrixEquiv R n n x 0 1))
        (fastMatrixEquiv R n (stepMatrixEquiv R n n x 1 0))
        (fastMatrixEquiv R n (stepMatrixEquiv R n n x 1 1)) := by
  rw [fastMatrixEquiv_succ, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    Matrix.coe_reindexAlgEquiv, Matrix.compAlgEquiv_apply, AlgEquiv.mapMatrix_apply,
    assembleBlocks_def]
  congr 2
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Recursive matrix representation of `bladeQuarter R n n A00 A01 A10 A11`. -/
@[simp]
theorem fastMatrixEquiv_bladeQuarter (n : ℕ) (A00 A01 A10 A11 : SplitClifford R n n) :
    fastMatrixEquiv R (n + 1) (bladeQuarter R n n A00 A01 A10 A11) =
      assembleBlocks R
        (fastMatrixEquiv R n (A00 + A11))
        (fastMatrixEquiv R n (parityAut R n n (A01 + A10)))
        (fastMatrixEquiv R n (A01 - A10))
        (fastMatrixEquiv R n (parityAut R n n (A00 - A11))) := by
  rw [fastMatrixEquiv_succ_apply, stepMatrixEquiv_bladeQuarter]; rfl

/-- Matrix representation of `rightSpinor R n n a0p a1p a0m a1m`. -/
@[simp]
theorem fastMatrixEquiv_rightSpinor (n : ℕ) (a0p a1p a0m a1m : SplitClifford R n n) :
    fastMatrixEquiv R (n + 1) (rightSpinor R n n a0p a1p a0m a1m) =
      assembleBlocks R
        (fastMatrixEquiv R n a0p)
        (fastMatrixEquiv R n (parityAut R n n a1p))
        (fastMatrixEquiv R n a1m)
        (fastMatrixEquiv R n (parityAut R n n a0m)) := by
  rw [fastMatrixEquiv_succ_apply, stepMatrixEquiv_rightSpinor]; rfl

/-- Matrix representation of `leftSpinor R n n b0p b1p b0m b1m`. -/
@[simp]
theorem fastMatrixEquiv_leftSpinor (n : ℕ) (b0p b1p b0m b1m : SplitClifford R n n) :
    fastMatrixEquiv R (n + 1) (leftSpinor R n n b0p b1p b0m b1m) =
      assembleBlocks R
        (fastMatrixEquiv R n b0p)
        (fastMatrixEquiv R n b1m)
        (fastMatrixEquiv R n (parityAut R n n b1p))
        (fastMatrixEquiv R n (parityAut R n n b0m)) := by
  rw [fastMatrixEquiv_succ_apply, stepMatrixEquiv_leftSpinor]; rfl

/-- Matrix representation of `embedSplit R n n a`. -/
@[simp]
theorem fastMatrixEquiv_embedSplit (n : ℕ) (a : SplitClifford R n n) :
    fastMatrixEquiv R (n + 1) (embedSplit R n n a) =
      assembleBlocks R
        (fastMatrixEquiv R n a) 0 0 (fastMatrixEquiv R n (parityAut R n n a)) := by
  rw [fastMatrixEquiv_succ_apply, stepMatrixEquiv_embedSplit]
  simp [map_zero]

/-- Matrix representation of `posGen R (n + 1) (n + 1) (Fin.last n)`. -/
@[simp]
theorem fastMatrixEquiv_posGen_last (n : ℕ) :
    fastMatrixEquiv R (n + 1) (posGen R (n + 1) (n + 1) (Fin.last n)) =
      assembleBlocks R (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) 1 1 0 := by
  rw [fastMatrixEquiv_succ_apply, stepMatrixEquiv_posGen_last]
  simp [map_zero, map_one]

/-- Matrix representation of `posGen R (n + 1) (n + 1) (Fin.castSucc k)`. -/
@[simp]
theorem fastMatrixEquiv_posGen_castSucc (n : ℕ) (k : Fin n) :
    fastMatrixEquiv R (n + 1) (posGen R (n + 1) (n + 1) (Fin.castSucc k)) =
      assembleBlocks R
        (fastMatrixEquiv R n (posGen R n n k)) 0 0 (-fastMatrixEquiv R n (posGen R n n k)) := by
  rw [← embedSplit_posGen, fastMatrixEquiv_embedSplit, parityAut_posGen, map_neg]

/-- Matrix representation of `negGen R (n + 1) (n + 1) (Fin.last n)`. -/
@[simp]
theorem fastMatrixEquiv_negGen_last (n : ℕ) :
    fastMatrixEquiv R (n + 1) (negGen R (n + 1) (n + 1) (Fin.last n)) =
      assembleBlocks R (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) 1 (-1) 0 := by
  rw [fastMatrixEquiv_succ_apply, stepMatrixEquiv_negGen_last]
  simp [map_zero, map_one, map_neg]

/-- Matrix representation of `negGen R (n + 1) (n + 1) (Fin.castSucc k)`. -/
@[simp]
theorem fastMatrixEquiv_negGen_castSucc (n : ℕ) (k : Fin n) :
    fastMatrixEquiv R (n + 1) (negGen R (n + 1) (n + 1) (Fin.castSucc k)) =
      assembleBlocks R
        (fastMatrixEquiv R n (negGen R n n k)) 0 0 (-fastMatrixEquiv R n (negGen R n n k)) := by
  rw [← embedSplit_negGen, fastMatrixEquiv_embedSplit, parityAut_negGen, map_neg]

/-- Matrix representation of `projPos R n n`. -/
@[simp]
theorem fastMatrixEquiv_projPos (n : ℕ) :
    fastMatrixEquiv R (n + 1) (projPos R n n) =
      assembleBlocks R (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) 0 0 0 := by
  rw [fastMatrixEquiv_succ_apply, stepMatrixEquiv_projPos]
  simp [map_zero, map_one]

/-- Matrix representation of `projNeg R n n`. -/
@[simp]
theorem fastMatrixEquiv_projNeg (n : ℕ) :
    fastMatrixEquiv R (n + 1) (projNeg R n n) =
      assembleBlocks R (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) 0 0 1 := by
  rw [fastMatrixEquiv_succ_apply, stepMatrixEquiv_projNeg]
  simp [map_zero, map_one]

end RecursiveEquiv

end

/-! ### 3. Direct coefficient-array butterfly algorithms `clifftArray` and `iclifftArray` -/

section QuarterArrays

/-- Canonical quarter-index equivalence `Fin 4 × Fin (4 ^ n) ≃ Fin (4 ^ (n + 1))`. -/
def quarterArrayEquiv (n : ℕ) : Fin 4 × Fin (4 ^ n) ≃ Fin (4 ^ (n + 1)) :=
  finProdFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv

/-- Defining formula for `quarterArrayEquiv`. -/
theorem quarterArrayEquiv_def (n : ℕ) :
    quarterArrayEquiv n = finProdFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv := rfl

/-- Underlying natural number value of `quarterArrayEquiv n (q, i)`. -/
@[simp]
theorem val_quarterArrayEquiv (n : ℕ) (q : Fin 4) (i : Fin (4 ^ n)) :
    (quarterArrayEquiv n (q, i) : ℕ) = (i : ℕ) + 4 ^ n * (q : ℕ) := rfl

/-- First coordinate of `(quarterArrayEquiv n).symm idx`. -/
@[simp]
theorem quarterArrayEquiv_symm_fst (n : ℕ) (idx : Fin (4 ^ (n + 1))) :
    ((quarterArrayEquiv n).symm idx).1 =
      ⟨(idx : ℕ) / 4 ^ n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (pow_succ 4 n))⟩ :=
  rfl

/-- Second coordinate of `(quarterArrayEquiv n).symm idx`. -/
@[simp]
theorem quarterArrayEquiv_symm_snd (n : ℕ) (idx : Fin (4 ^ (n + 1))) :
    ((quarterArrayEquiv n).symm idx).2 = ⟨(idx : ℕ) % 4 ^ n, Nat.mod_lt _ (by positivity)⟩ := rfl

/-- Extract the `A₀₀` quarter (indices `0 .. 4^n - 1`) of a length-`4^(n+1)` array. -/
def quarter00 {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) : Fin (4 ^ n) → R :=
  fun i ↦ v (quarterArrayEquiv n (0, i))

/-- Extract the `A₀₁` quarter (indices `4^n .. 2·4^n - 1`) of a length-`4^(n+1)` array. -/
def quarter01 {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) : Fin (4 ^ n) → R :=
  fun i ↦ v (quarterArrayEquiv n (1, i))

/-- Extract the `A₁₀` quarter (indices `2·4^n .. 3·4^n - 1`) of a length-`4^(n+1)` array. -/
def quarter10 {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) : Fin (4 ^ n) → R :=
  fun i ↦ v (quarterArrayEquiv n (2, i))

/-- Extract the `A₁₁` quarter (indices `3·4^n .. 4^(n+1) - 1`) of a length-`4^(n+1)` array. -/
def quarter11 {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) : Fin (4 ^ n) → R :=
  fun i ↦ v (quarterArrayEquiv n (3, i))

/-- Defining formula for `quarter00`. -/
theorem quarter00_def {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) :
    quarter00 v = fun i ↦ v (quarterArrayEquiv n (0, i)) := rfl

/-- Defining formula for `quarter01`. -/
theorem quarter01_def {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) :
    quarter01 v = fun i ↦ v (quarterArrayEquiv n (1, i)) := rfl

/-- Defining formula for `quarter10`. -/
theorem quarter10_def {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) :
    quarter10 v = fun i ↦ v (quarterArrayEquiv n (2, i)) := rfl

/-- Defining formula for `quarter11`. -/
theorem quarter11_def {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) :
    quarter11 v = fun i ↦ v (quarterArrayEquiv n (3, i)) := rfl

@[simp] theorem quarter00_apply {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R)
    (i : Fin (4 ^ n)) : quarter00 v i = v (quarterArrayEquiv n (0, i)) := rfl
@[simp] theorem quarter01_apply {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R)
    (i : Fin (4 ^ n)) : quarter01 v i = v (quarterArrayEquiv n (1, i)) := rfl
@[simp] theorem quarter10_apply {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R)
    (i : Fin (4 ^ n)) : quarter10 v i = v (quarterArrayEquiv n (2, i)) := rfl
@[simp] theorem quarter11_apply {R : Type*} {n : ℕ} (v : Fin (4 ^ (n + 1)) → R)
    (i : Fin (4 ^ n)) : quarter11 v i = v (quarterArrayEquiv n (3, i)) := rfl

/-- Concatenate four length-`4^n` arrays `(A₀₀, A₀₁, A₁₀, A₁₁)` into a length-`4^(n+1)` array. -/
def assembleQuarterArrays (R : Type*) {n : ℕ}
    (A00 A01 A10 A11 : Fin (4 ^ n) → R) : Fin (4 ^ (n + 1)) → R :=
  fun idx ↦
    let p := (quarterArrayEquiv n).symm idx
    (![A00, A01, A10, A11] : Fin 4 → Fin (4 ^ n) → R) p.1 p.2

/-- Defining formula for `assembleQuarterArrays`. -/
theorem assembleQuarterArrays_def (R : Type*) {n : ℕ}
    (A00 A01 A10 A11 : Fin (4 ^ n) → R) :
    assembleQuarterArrays R A00 A01 A10 A11 = fun idx ↦
      let p := (quarterArrayEquiv n).symm idx
      (![A00, A01, A10, A11] : Fin 4 → Fin (4 ^ n) → R) p.1 p.2 := rfl

/-- Evaluation of `assembleQuarterArrays` on `quarterArrayEquiv n (q, i)`. -/
@[simp]
theorem assembleQuarterArrays_apply_quarterArrayEquiv (R : Type*) {n : ℕ}
    (A00 A01 A10 A11 : Fin (4 ^ n) → R) (q : Fin 4) (i : Fin (4 ^ n)) :
    assembleQuarterArrays R A00 A01 A10 A11 (quarterArrayEquiv n (q, i)) =
      (![A00, A01, A10, A11] : Fin 4 → Fin (4 ^ n) → R) q i := by
  simp [assembleQuarterArrays_def]

@[simp] theorem quarter00_assembleQuarterArrays (R : Type*) {n : ℕ}
    (A00 A01 A10 A11 : Fin (4 ^ n) → R) :
    quarter00 (assembleQuarterArrays R A00 A01 A10 A11) = A00 := by ext i; simp
@[simp] theorem quarter01_assembleQuarterArrays (R : Type*) {n : ℕ}
    (A00 A01 A10 A11 : Fin (4 ^ n) → R) :
    quarter01 (assembleQuarterArrays R A00 A01 A10 A11) = A01 := by ext i; simp
@[simp] theorem quarter10_assembleQuarterArrays (R : Type*) {n : ℕ}
    (A00 A01 A10 A11 : Fin (4 ^ n) → R) :
    quarter10 (assembleQuarterArrays R A00 A01 A10 A11) = A10 := by ext i; simp
@[simp] theorem quarter11_assembleQuarterArrays (R : Type*) {n : ℕ}
    (A00 A01 A10 A11 : Fin (4 ^ n) → R) :
    quarter11 (assembleQuarterArrays R A00 A01 A10 A11) = A11 := by ext i; simp

/-- Reassembling the four quarters of `v` reconstructs `v`. -/
@[simp]
theorem assembleQuarterArrays_quarter (R : Type*) {n : ℕ}
    (v : Fin (4 ^ (n + 1)) → R) :
    assembleQuarterArrays R (quarter00 v) (quarter01 v) (quarter10 v) (quarter11 v) = v := by
  ext idx
  obtain ⟨⟨q, i⟩, rfl⟩ := (quarterArrayEquiv n).surjective idx
  fin_cases q <;> simp

/-- Extensionality for length-`4^(n+1)` arrays via their four quarters. -/
theorem assembleQuarterArrays_ext {R : Type*} {n : ℕ}
    {u v : Fin (4 ^ (n + 1)) → R}
    (h00 : quarter00 u = quarter00 v) (h01 : quarter01 u = quarter01 v)
    (h10 : quarter10 u = quarter10 v) (h11 : quarter11 u = quarter11 v) : u = v := by
  rw [← assembleQuarterArrays_quarter R u, ← assembleQuarterArrays_quarter R v,
    h00, h01, h10, h11]

@[simp] theorem quarter00_add {R : Type*} [Add R] {n : ℕ} (u v : Fin (4 ^ (n + 1)) → R) :
    quarter00 (u + v) = quarter00 u + quarter00 v := rfl
@[simp] theorem quarter01_add {R : Type*} [Add R] {n : ℕ} (u v : Fin (4 ^ (n + 1)) → R) :
    quarter01 (u + v) = quarter01 u + quarter01 v := rfl
@[simp] theorem quarter10_add {R : Type*} [Add R] {n : ℕ} (u v : Fin (4 ^ (n + 1)) → R) :
    quarter10 (u + v) = quarter10 u + quarter10 v := rfl
@[simp] theorem quarter11_add {R : Type*} [Add R] {n : ℕ} (u v : Fin (4 ^ (n + 1)) → R) :
    quarter11 (u + v) = quarter11 u + quarter11 v := rfl

@[simp] theorem quarter00_sub {R : Type*} [Sub R] {n : ℕ} (u v : Fin (4 ^ (n + 1)) → R) :
    quarter00 (u - v) = quarter00 u - quarter00 v := rfl
@[simp] theorem quarter01_sub {R : Type*} [Sub R] {n : ℕ} (u v : Fin (4 ^ (n + 1)) → R) :
    quarter01 (u - v) = quarter01 u - quarter01 v := rfl
@[simp] theorem quarter10_sub {R : Type*} [Sub R] {n : ℕ} (u v : Fin (4 ^ (n + 1)) → R) :
    quarter10 (u - v) = quarter10 u - quarter10 v := rfl
@[simp] theorem quarter11_sub {R : Type*} [Sub R] {n : ℕ} (u v : Fin (4 ^ (n + 1)) → R) :
    quarter11 (u - v) = quarter11 u - quarter11 v := rfl

@[simp] theorem quarter00_neg {R : Type*} [Neg R] {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) :
    quarter00 (-v) = -quarter00 v := rfl
@[simp] theorem quarter01_neg {R : Type*} [Neg R] {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) :
    quarter01 (-v) = -quarter01 v := rfl
@[simp] theorem quarter10_neg {R : Type*} [Neg R] {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) :
    quarter10 (-v) = -quarter10 v := rfl
@[simp] theorem quarter11_neg {R : Type*} [Neg R] {n : ℕ} (v : Fin (4 ^ (n + 1)) → R) :
    quarter11 (-v) = -quarter11 v := rfl

@[simp] theorem quarter00_smul {S R : Type*} [SMul S R] {n : ℕ} (s : S)
    (v : Fin (4 ^ (n + 1)) → R) : quarter00 (s • v) = s • quarter00 v := rfl
@[simp] theorem quarter01_smul {S R : Type*} [SMul S R] {n : ℕ} (s : S)
    (v : Fin (4 ^ (n + 1)) → R) : quarter01 (s • v) = s • quarter01 v := rfl
@[simp] theorem quarter10_smul {S R : Type*} [SMul S R] {n : ℕ} (s : S)
    (v : Fin (4 ^ (n + 1)) → R) : quarter10 (s • v) = s • quarter10 v := rfl
@[simp] theorem quarter11_smul {S R : Type*} [SMul S R] {n : ℕ} (s : S)
    (v : Fin (4 ^ (n + 1)) → R) : quarter11 (s • v) = s • quarter11 v := rfl

@[simp] theorem quarter00_zero {R : Type*} [Zero R] {n : ℕ} :
    quarter00 (0 : Fin (4 ^ (n + 1)) → R) = 0 := rfl
@[simp] theorem quarter01_zero {R : Type*} [Zero R] {n : ℕ} :
    quarter01 (0 : Fin (4 ^ (n + 1)) → R) = 0 := rfl
@[simp] theorem quarter10_zero {R : Type*} [Zero R] {n : ℕ} :
    quarter10 (0 : Fin (4 ^ (n + 1)) → R) = 0 := rfl
@[simp] theorem quarter11_zero {R : Type*} [Zero R] {n : ℕ} :
    quarter11 (0 : Fin (4 ^ (n + 1)) → R) = 0 := rfl

@[simp] theorem assembleQuarterArrays_add (R : Type*) [Add R] {n : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : Fin (4 ^ n) → R) :
    assembleQuarterArrays R A00 A01 A10 A11 + assembleQuarterArrays R B00 B01 B10 B11 =
      assembleQuarterArrays R (A00 + B00) (A01 + B01) (A10 + B10) (A11 + B11) := by
  apply assembleQuarterArrays_ext <;> simp

@[simp] theorem assembleQuarterArrays_sub (R : Type*) [Sub R] {n : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : Fin (4 ^ n) → R) :
    assembleQuarterArrays R A00 A01 A10 A11 - assembleQuarterArrays R B00 B01 B10 B11 =
      assembleQuarterArrays R (A00 - B00) (A01 - B01) (A10 - B10) (A11 - B11) := by
  apply assembleQuarterArrays_ext <;> simp

@[simp] theorem assembleQuarterArrays_neg (R : Type*) [Neg R] {n : ℕ}
    (A00 A01 A10 A11 : Fin (4 ^ n) → R) :
    -assembleQuarterArrays R A00 A01 A10 A11 =
      assembleQuarterArrays R (-A00) (-A01) (-A10) (-A11) := by
  apply assembleQuarterArrays_ext <;> simp

@[simp] theorem assembleQuarterArrays_smul {S : Type*} (R : Type*) [SMul S R] {n : ℕ}
    (s : S) (A00 A01 A10 A11 : Fin (4 ^ n) → R) :
    s • assembleQuarterArrays R A00 A01 A10 A11 =
      assembleQuarterArrays R (s • A00) (s • A01) (s • A10) (s • A11) := by
  apply assembleQuarterArrays_ext <;> simp

@[simp] theorem assembleQuarterArrays_zero (R : Type*) [Zero R] {n : ℕ} :
    assembleQuarterArrays R (0 : Fin (4 ^ n) → R) 0 0 0 = 0 := by
  apply assembleQuarterArrays_ext <;> simp

end QuarterArrays

section ButterflyAlgorithms

/-- Grade-parity involution `α` acting directly on a length-`4^n` blade coefficient array:
on `(A₀₀, A₀₁, A₁₀, A₁₁)`, it applies `+α`, `-α`, `-α`, `+α` recursively. -/
def arrayParityFlip (R : Type*) [CommRing R] :
    (n : ℕ) → (Fin (4 ^ n) → R) → (Fin (4 ^ n) → R)
  | 0 => id
  | n + 1 => fun v ↦
    assembleQuarterArrays R
      (arrayParityFlip R n (quarter00 v))
      (-arrayParityFlip R n (quarter01 v))
      (-arrayParityFlip R n (quarter10 v))
      (arrayParityFlip R n (quarter11 v))

@[simp] theorem arrayParityFlip_zero (R : Type*) [CommRing R] (v : Fin (4 ^ 0) → R) :
    arrayParityFlip R 0 v = v := rfl

theorem arrayParityFlip_succ (R : Type*) [CommRing R] (n : ℕ) (v : Fin (4 ^ (n + 1)) → R) :
    arrayParityFlip R (n + 1) v =
      assembleQuarterArrays R
        (arrayParityFlip R n (quarter00 v))
        (-arrayParityFlip R n (quarter01 v))
        (-arrayParityFlip R n (quarter10 v))
        (arrayParityFlip R n (quarter11 v)) := rfl

@[simp] theorem arrayParityFlip_neg (R : Type*) [CommRing R] (n : ℕ) (v : Fin (4 ^ n) → R) :
    arrayParityFlip R n (-v) = -arrayParityFlip R n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [arrayParityFlip_succ, ih]

@[simp] theorem arrayParityFlip_add (R : Type*) [CommRing R] (n : ℕ)
    (u v : Fin (4 ^ n) → R) :
    arrayParityFlip R n (u + v) = arrayParityFlip R n u + arrayParityFlip R n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext idx
    obtain ⟨⟨q, i⟩, rfl⟩ := (quarterArrayEquiv n).surjective idx
    fin_cases q <;> simp [arrayParityFlip_succ, ih, add_comm]

@[simp] theorem arrayParityFlip_sub (R : Type*) [CommRing R] (n : ℕ)
    (u v : Fin (4 ^ n) → R) :
    arrayParityFlip R n (u - v) = arrayParityFlip R n u - arrayParityFlip R n v := by
  rw [sub_eq_add_neg, arrayParityFlip_add, arrayParityFlip_neg, ← sub_eq_add_neg]

private lemma smul_neg_of_tower {S R : Type*} [CommRing R] [SMul S R] [IsScalarTower S R R]
    (s : S) (x : R) : s • (-x) = -(s • x) := by
  rw [← one_mul (-x), ← smul_mul_assoc, mul_neg, smul_mul_assoc, one_mul]

@[simp] theorem arrayParityFlip_smul {S : Type*} (R : Type*) [CommRing R] [SMul S R]
    [IsScalarTower S R R] (n : ℕ) (s : S) (v : Fin (4 ^ n) → R) :
    arrayParityFlip R n (s • v) = s • arrayParityFlip R n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext idx
    obtain ⟨⟨q, i⟩, rfl⟩ := (quarterArrayEquiv n).surjective idx
    fin_cases q
    · simp [arrayParityFlip_succ, ih]
    · simp [arrayParityFlip_succ, ih, smul_neg_of_tower]
    · simp [arrayParityFlip_succ, ih, smul_neg_of_tower]
    · simp [arrayParityFlip_succ, ih]

@[simp] theorem arrayParityFlip_arrayParityFlip (R : Type*) [CommRing R] (n : ℕ)
    (v : Fin (4 ^ n) → R) :
    arrayParityFlip R n (arrayParityFlip R n v) = v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [arrayParityFlip_succ, ih]

/-- Direct forward fast Clifford transform `clifftArray` mapping a length-`4^n` blade coefficient
array to its `2^n × 2^n` matrix representation. -/
def clifftArray (R : Type*) [CommRing R] :
    (n : ℕ) → (Fin (4 ^ n) → R) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R
  | 0 => fun v ↦ Matrix.of fun _ _ ↦ v 0
  | n + 1 => fun v ↦
    let A00 := quarter00 v
    let A01 := quarter01 v
    let A10 := quarter10 v
    let A11 := quarter11 v
    let a0p := A00 + A11
    let a1p := A01 + A10
    let a1m := A01 - A10
    let a0m := A00 - A11
    assembleBlocks R
      (clifftArray R n a0p)
      (clifftArray R n (arrayParityFlip R n a1p))
      (clifftArray R n a1m)
      (clifftArray R n (arrayParityFlip R n a0m))

@[simp] theorem clifftArray_zero (R : Type*) [CommRing R] (v : Fin (4 ^ 0) → R) :
    clifftArray R 0 v = Matrix.of fun _ _ ↦ v 0 := rfl

theorem clifftArray_succ (R : Type*) [CommRing R] (n : ℕ) (v : Fin (4 ^ (n + 1)) → R) :
    clifftArray R (n + 1) v =
      assembleBlocks R
        (clifftArray R n (quarter00 v + quarter11 v))
        (clifftArray R n (arrayParityFlip R n (quarter01 v + quarter10 v)))
        (clifftArray R n (quarter01 v - quarter10 v))
        (clifftArray R n (arrayParityFlip R n (quarter00 v - quarter11 v))) := rfl

@[simp] theorem clifftArray_assembleQuarterArrays (R : Type*) [CommRing R] (n : ℕ)
    (A00 A01 A10 A11 : Fin (4 ^ n) → R) :
    clifftArray R (n + 1) (assembleQuarterArrays R A00 A01 A10 A11) =
      assembleBlocks R
        (clifftArray R n (A00 + A11))
        (clifftArray R n (arrayParityFlip R n (A01 + A10)))
        (clifftArray R n (A01 - A10))
        (clifftArray R n (arrayParityFlip R n (A00 - A11))) := by
  simp [clifftArray_succ]

/-- Direct inverse fast Clifford transform `iclifftArray` recovering a length-`4^n` blade
coefficient array from a `2^n × 2^n` matrix whenever `2` is invertible in `R`. -/
def iclifftArray (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R → (Fin (4 ^ n) → R)
  | 0 => fun M _ ↦ M 0 0
  | n + 1 => fun M ↦
    let a0p := iclifftArray R n (block00 M)
    let a1p := arrayParityFlip R n (iclifftArray R n (block01 M))
    let a1m := iclifftArray R n (block10 M)
    let a0m := arrayParityFlip R n (iclifftArray R n (block11 M))
    assembleQuarterArrays R
      (⅟(2 : R) • (a0p + a0m))
      (⅟(2 : R) • (a1p + a1m))
      (⅟(2 : R) • (a1p - a1m))
      (⅟(2 : R) • (a0p - a0m))

@[simp] theorem iclifftArray_zero (R : Type*) [CommRing R] [Invertible (2 : R)]
    (M : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) R) :
    iclifftArray R 0 M = fun _ ↦ M 0 0 := rfl

theorem iclifftArray_succ (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ)
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    iclifftArray R (n + 1) M =
      assembleQuarterArrays R
        (⅟(2 : R) • (iclifftArray R n (block00 M) +
          arrayParityFlip R n (iclifftArray R n (block11 M))))
        (⅟(2 : R) • (arrayParityFlip R n (iclifftArray R n (block01 M)) +
          iclifftArray R n (block10 M)))
        (⅟(2 : R) • (arrayParityFlip R n (iclifftArray R n (block01 M)) -
          iclifftArray R n (block10 M)))
        (⅟(2 : R) • (iclifftArray R n (block00 M) -
          arrayParityFlip R n (iclifftArray R n (block11 M)))) := rfl

@[simp] theorem iclifftArray_assembleBlocks (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ)
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    iclifftArray R (n + 1) (assembleBlocks R B00 B01 B10 B11) =
      assembleQuarterArrays R
        (⅟(2 : R) • (iclifftArray R n B00 + arrayParityFlip R n (iclifftArray R n B11)))
        (⅟(2 : R) • (arrayParityFlip R n (iclifftArray R n B01) + iclifftArray R n B10))
        (⅟(2 : R) • (arrayParityFlip R n (iclifftArray R n B01) - iclifftArray R n B10))
        (⅟(2 : R) • (iclifftArray R n B00 - arrayParityFlip R n (iclifftArray R n B11))) := by
  simp [iclifftArray_succ]

private lemma invOf_two_smul_add_sub {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup A] [Module R A] (u v : A) :
    ⅟(2 : R) • ((u + v) + (u - v)) = u := by
  rw [show (u + v) + (u - v) = u + u by abel, ← two_smul R u, smul_smul,
    invOf_mul_self, one_smul]

private lemma invOf_two_smul_sub_sub {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup A] [Module R A] (u v : A) :
    ⅟(2 : R) • ((u + v) - (u - v)) = v := by
  rw [show (u + v) - (u - v) = v + v by abel, ← two_smul R v, smul_smul,
    invOf_mul_self, one_smul]

/-- `iclifftArray R n` is a left inverse to `clifftArray R n`. -/
@[simp]
theorem iclifftArray_clifftArray (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (v : Fin (4 ^ n) → R) :
    iclifftArray R n (clifftArray R n v) = v := by
  induction n with
  | zero =>
    ext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; rfl
  | succ n ih =>
    rw [clifftArray_succ, iclifftArray_assembleBlocks, ih, ih, ih, ih,
      arrayParityFlip_arrayParityFlip, arrayParityFlip_arrayParityFlip,
      invOf_two_smul_add_sub, invOf_two_smul_add_sub,
      invOf_two_smul_sub_sub, invOf_two_smul_sub_sub, assembleQuarterArrays_quarter]

/-- `iclifftArray R n` is a right inverse to `clifftArray R n`. -/
@[simp]
theorem clifftArray_iclifftArray (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    clifftArray R n (iclifftArray R n M) = M := by
  induction n with
  | zero =>
    ext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi hj; rfl
  | succ n ih =>
    rw [iclifftArray_succ, clifftArray_assembleQuarterArrays, ← smul_add, ← smul_add,
      ← smul_sub, ← smul_sub, invOf_two_smul_add_sub, invOf_two_smul_add_sub,
      invOf_two_smul_sub_sub, invOf_two_smul_sub_sub, arrayParityFlip_arrayParityFlip,
      arrayParityFlip_arrayParityFlip, ih, ih, ih, ih, assembleBlocks_block]

end ButterflyAlgorithms

noncomputable section

section CoeffEquiv

/-- Addition distributes over `bladeQuarter`. -/
theorem bladeQuarter_add (R : Type*) [CommRing R] (p q : ℕ)
    (A00 A01 A10 A11 B00 B01 B10 B11 : SplitClifford R p q) :
    bladeQuarter R p q (A00 + B00) (A01 + B01) (A10 + B10) (A11 + B11) =
      bladeQuarter R p q A00 A01 A10 A11 + bladeQuarter R p q B00 B01 B10 B11 := by
  simp only [bladeQuarter_def, map_add, mul_add]; abel

/-- Scalar multiplication distributes over `bladeQuarter`. -/
theorem bladeQuarter_smul (R : Type*) [CommRing R] (p q : ℕ) (r : R)
    (A00 A01 A10 A11 : SplitClifford R p q) :
    bladeQuarter R p q (r • A00) (r • A01) (r • A10) (r • A11) =
      r • bladeQuarter R p q A00 A01 A10 A11 := by
  simp only [bladeQuarter_def, map_smul, mul_smul_comm, smul_add]

/-- Canonical `R`-linear equivalence `(Fin (4 ^ n) → R) ≃ₗ[R] SplitClifford R n n` identifying
length-`4^n` blade coefficient arrays with multivectors in `Cl(n, n)`. -/
def splitCliffordCoeffEquiv (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (n : ℕ) → (Fin (4 ^ n) → R) ≃ₗ[R] SplitClifford R n n
  | 0 =>
    { toFun := fun v ↦ algebraMap R (SplitClifford R 0 0) (v 0)
      invFun := fun a _ ↦ splitCliffordZeroEquiv R a
      left_inv := fun v ↦ funext fun i ↦ by
        have hi : i = 0 := Fin.ext (by omega)
        subst hi; simp
      right_inv := fun a ↦ (splitCliffordZero_eq_algebraMap R a).symm
      map_add' := fun u v ↦ by simp
      map_smul' := fun r v ↦ by simp [Algebra.smul_def] }
  | n + 1 =>
    let qEquiv : (Fin (4 ^ (n + 1)) → R) ≃ₗ[R]
        ((Fin (4 ^ n) → R) × (Fin (4 ^ n) → R) × (Fin (4 ^ n) → R) × (Fin (4 ^ n) → R)) :=
      { toFun := fun v ↦ (quarter00 v, quarter01 v, quarter10 v, quarter11 v)
        invFun := fun q4 ↦ assembleQuarterArrays R q4.1 q4.2.1 q4.2.2.1 q4.2.2.2
        left_inv := fun v ↦ assembleQuarterArrays_quarter R v
        right_inv := fun q4 ↦ by rcases q4 with ⟨a, b, c, d⟩; ext <;> simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let bEquiv : (SplitClifford R n n × SplitClifford R n n ×
        SplitClifford R n n × SplitClifford R n n) ≃ₗ[R] SplitClifford R (n + 1) (n + 1) :=
      { toFun := fun q4 ↦ bladeQuarter R n n q4.1 q4.2.1 q4.2.2.1 q4.2.2.2
        invFun := fun x ↦
          let X := stepMatrixEquiv R n n x
          let a0p := X 0 0
          let a1p := parityAut R n n (X 0 1)
          let a0m := parityAut R n n (X 1 1)
          let a1m := X 1 0
          (⅟(2 : R) • (a0p + a0m), ⅟(2 : R) • (a1p + a1m),
            ⅟(2 : R) • (a1p - a1m), ⅟(2 : R) • (a0p - a0m))
        left_inv := fun q4 ↦ by
          rcases q4 with ⟨A00, A01, A10, A11⟩
          dsimp only
          rw [stepMatrixEquiv_bladeQuarter]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            parityAut_parityAut, invOf_two_smul_add_sub, invOf_two_smul_sub_sub]
        right_inv := fun x ↦ by
          obtain ⟨⟨a0p, a1p, a0m, a1m⟩, rfl, _⟩ := existsUnique_rightSpinor R n n x
          simp only [stepMatrixEquiv_rightSpinor, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, parityAut_parityAut]
          exact (bladeQuarter_of_rightSpinor R n n a0p a1p a0m a1m).symm
        map_add' := fun q4 r4 ↦ bladeQuarter_add R n n q4.1 q4.2.1 q4.2.2.1 q4.2.2.2
          r4.1 r4.2.1 r4.2.2.1 r4.2.2.2
        map_smul' := fun r q4 ↦ bladeQuarter_smul R n n r q4.1 q4.2.1 q4.2.2.1 q4.2.2.2 }
    qEquiv.trans
      ((LinearEquiv.prodCongr (splitCliffordCoeffEquiv R n)
        (LinearEquiv.prodCongr (splitCliffordCoeffEquiv R n)
          (LinearEquiv.prodCongr (splitCliffordCoeffEquiv R n)
            (splitCliffordCoeffEquiv R n)))).trans bEquiv)

/-- Base-case evaluation of `splitCliffordCoeffEquiv R 0`. -/
theorem splitCliffordCoeffEquiv_zero (R : Type*) [CommRing R]
    [Invertible (2 : R)] (v : Fin (4 ^ 0) → R) :
    splitCliffordCoeffEquiv R 0 v = algebraMap R (SplitClifford R 0 0) (v 0) := rfl

/-- Base-case evaluation of `(splitCliffordCoeffEquiv R 0).symm`. -/
theorem splitCliffordCoeffEquiv_zero_symm (R : Type*) [CommRing R]
    [Invertible (2 : R)] (a : SplitClifford R 0 0) :
    (splitCliffordCoeffEquiv R 0).symm a = fun _ ↦ splitCliffordZeroEquiv R a := rfl

/-- Recursive step formula for `splitCliffordCoeffEquiv R (n + 1)`. -/
theorem splitCliffordCoeffEquiv_succ (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (v : Fin (4 ^ (n + 1)) → R) :
    splitCliffordCoeffEquiv R (n + 1) v =
      bladeQuarter R n n
        (splitCliffordCoeffEquiv R n (quarter00 v))
        (splitCliffordCoeffEquiv R n (quarter01 v))
        (splitCliffordCoeffEquiv R n (quarter10 v))
        (splitCliffordCoeffEquiv R n (quarter11 v)) := rfl

@[simp] theorem splitCliffordCoeffEquiv_assembleQuarterArrays (R : Type*) [CommRing R]
    [Invertible (2 : R)] (n : ℕ) (A00 A01 A10 A11 : Fin (4 ^ n) → R) :
    splitCliffordCoeffEquiv R (n + 1) (assembleQuarterArrays R A00 A01 A10 A11) =
      bladeQuarter R n n
        (splitCliffordCoeffEquiv R n A00)
        (splitCliffordCoeffEquiv R n A01)
        (splitCliffordCoeffEquiv R n A10)
        (splitCliffordCoeffEquiv R n A11) := by
  simp [splitCliffordCoeffEquiv_succ]

@[simp] theorem splitCliffordCoeffEquiv_symm_bladeQuarter (R : Type*) [CommRing R]
    [Invertible (2 : R)] (n : ℕ) (A00 A01 A10 A11 : SplitClifford R n n) :
    (splitCliffordCoeffEquiv R (n + 1)).symm (bladeQuarter R n n A00 A01 A10 A11) =
      assembleQuarterArrays R
        ((splitCliffordCoeffEquiv R n).symm A00)
        ((splitCliffordCoeffEquiv R n).symm A01)
        ((splitCliffordCoeffEquiv R n).symm A10)
        ((splitCliffordCoeffEquiv R n).symm A11) :=
  (splitCliffordCoeffEquiv R (n + 1)).injective (by simp)

private lemma parityAut_bladeQuarter (R : Type*) [CommRing R] (n : ℕ)
    (A00 A01 A10 A11 : SplitClifford R n n) :
    parityAut R (n + 1) (n + 1) (bladeQuarter R n n A00 A01 A10 A11) =
      bladeQuarter R n n
        (parityAut R n n A00)
        (-parityAut R n n A01)
        (-parityAut R n n A10)
        (parityAut R n n A11) := by
  simp only [bladeQuarter_def, map_add, map_mul, parityAut_embedSplit, parityAut_posGen,
    parityAut_negGen, map_neg, neg_mul, mul_neg, neg_neg]

/-- `splitCliffordCoeffEquiv` intertwines `arrayParityFlip` with `parityAut`. -/
@[simp]
theorem splitCliffordCoeffEquiv_arrayParityFlip (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (v : Fin (4 ^ n) → R) :
    splitCliffordCoeffEquiv R n (arrayParityFlip R n v) =
      parityAut R n n (splitCliffordCoeffEquiv R n v) := by
  induction n with
  | zero =>
    rw [arrayParityFlip_zero, splitCliffordCoeffEquiv_zero, parityAut_apply,
      CliffordAlgebra.involute.commutes]
  | succ n ih =>
    rw [arrayParityFlip_succ, splitCliffordCoeffEquiv_assembleQuarterArrays,
      splitCliffordCoeffEquiv_succ, parityAut_bladeQuarter, map_neg, map_neg, ih, ih, ih, ih]

/-- `clifftArray R n v` equals `fastMatrixEquiv R n (splitCliffordCoeffEquiv R n v)`. -/
theorem clifftArray_eq_fastMatrixEquiv (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (v : Fin (4 ^ n) → R) :
    clifftArray R n v = fastMatrixEquiv R n (splitCliffordCoeffEquiv R n v) := by
  induction n with
  | zero =>
    rw [clifftArray_zero, splitCliffordCoeffEquiv_zero, fastMatrixEquiv_zero_apply,
      splitCliffordZeroEquiv_algebraMap]
  | succ n ih =>
    rw [clifftArray_succ, splitCliffordCoeffEquiv_succ, fastMatrixEquiv_bladeQuarter,
      ← map_add, ← map_add, ← map_sub, ← map_sub,
      ← splitCliffordCoeffEquiv_arrayParityFlip, ← splitCliffordCoeffEquiv_arrayParityFlip,
      ih, ih, ih, ih]

/-- `iclifftArray R n M` equals
`(splitCliffordCoeffEquiv R n).symm ((fastMatrixEquiv R n).symm M)`. -/
theorem iclifftArray_eq_fastMatrixEquiv_symm (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    iclifftArray R n M = (splitCliffordCoeffEquiv R n).symm ((fastMatrixEquiv R n).symm M) := by
  apply (splitCliffordCoeffEquiv R n).injective
  apply (fastMatrixEquiv R n).injective
  rw [← clifftArray_eq_fastMatrixEquiv, clifftArray_iclifftArray,
    LinearEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- `clifftArray` intertwines Clifford algebra multiplication with matrix multiplication. -/
theorem clifftArray_mul (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (u v : Fin (4 ^ n) → R) :
    clifftArray R n
      ((splitCliffordCoeffEquiv R n).symm
        (splitCliffordCoeffEquiv R n u * splitCliffordCoeffEquiv R n v)) =
      clifftArray R n u * clifftArray R n v := by
  rw [clifftArray_eq_fastMatrixEquiv, LinearEquiv.apply_symm_apply, map_mul,
    ← clifftArray_eq_fastMatrixEquiv, ← clifftArray_eq_fastMatrixEquiv]

/-- Concrete evaluation of `splitCliffordCoeffEquiv R 1` on `![c₀, c₁, c₂, c₃]` in `Cl(1, 1)`. -/
theorem splitCliffordCoeffEquiv_one_apply (R : Type*) [CommRing R] [Invertible (2 : R)]
    (c₀ c₁ c₂ c₃ : R) :
    splitCliffordCoeffEquiv R 1 ![c₀, c₁, c₂, c₃] =
      c₀ • 1 + c₁ • posGen R 1 1 0 + c₂ • negGen R 1 1 0 +
        c₃ • (negGen R 1 1 0 * posGen R 1 1 0) := by
  rw [splitCliffordCoeffEquiv_succ]
  have hq0 : quarter00 (n := 0) ![c₀, c₁, c₂, c₃] = fun _ ↦ c₀ := by ext i; fin_cases i; rfl
  have hq1 : quarter01 (n := 0) ![c₀, c₁, c₂, c₃] = fun _ ↦ c₁ := by ext i; fin_cases i; rfl
  have hq2 : quarter10 (n := 0) ![c₀, c₁, c₂, c₃] = fun _ ↦ c₂ := by ext i; fin_cases i; rfl
  have hq3 : quarter11 (n := 0) ![c₀, c₁, c₂, c₃] = fun _ ↦ c₃ := by ext i; fin_cases i; rfl
  rw [hq0, hq1, hq2, hq3, splitCliffordCoeffEquiv_zero, splitCliffordCoeffEquiv_zero,
    splitCliffordCoeffEquiv_zero, splitCliffordCoeffEquiv_zero, bladeQuarter_def]
  simp only [← Algebra.algebraMap_eq_smul_one, AlgHom.commutes, Fin.last_zero]
  simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

/-- Concrete `2 × 2` matrix evaluation of `clifftArray R 1` on `![c₀, c₁, c₂, c₃]`. -/
theorem clifftArray_one_apply (R : Type*) [CommRing R] (c₀ c₁ c₂ c₃ : R) :
    clifftArray R 1 ![c₀, c₁, c₂, c₃] =
      Matrix.of (m := Fin 2) (n := Fin 2) ![![c₀ + c₃, c₁ + c₂], ![c₁ - c₂, c₀ - c₃]] := by
  rw [clifftArray_succ]
  have hq0 : quarter00 (n := 0) ![c₀, c₁, c₂, c₃] = fun _ ↦ c₀ := by ext i; fin_cases i; rfl
  have hq1 : quarter01 (n := 0) ![c₀, c₁, c₂, c₃] = fun _ ↦ c₁ := by ext i; fin_cases i; rfl
  have hq2 : quarter10 (n := 0) ![c₀, c₁, c₂, c₃] = fun _ ↦ c₂ := by ext i; fin_cases i; rfl
  have hq3 : quarter11 (n := 0) ![c₀, c₁, c₂, c₃] = fun _ ↦ c₃ := by ext i; fin_cases i; rfl
  rw [hq0, hq1, hq2, hq3]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end CoeffEquiv

end

/-! ### 4. Generator symmetry and antisymmetry -/

section GeneratorSymmetry

/-- Every positive generator matrix `fastMatrixEquiv R n (posGen R n n k)` is symmetric. -/
theorem fastMatrixEquiv_posGen_transpose (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (k : Fin n) :
    (fastMatrixEquiv R n (posGen R n n k))ᵀ = fastMatrixEquiv R n (posGen R n n k) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    induction k using Fin.lastCases with
    | last => simp
    | cast j => simp [ih j]

/-- Every negative generator matrix `fastMatrixEquiv R n (negGen R n n k)` is antisymmetric. -/
theorem fastMatrixEquiv_negGen_transpose (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (k : Fin n) :
    (fastMatrixEquiv R n (negGen R n n k))ᵀ = -fastMatrixEquiv R n (negGen R n n k) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    induction k using Fin.lastCases with
    | last => simp
    | cast j => simp [ih j]

/-- Matrix symmetry predicate `(fastMatrixEquiv R n (posGen R n n k)).IsSymm`. -/
theorem isSymm_fastMatrixEquiv_posGen (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (k : Fin n) :
    (fastMatrixEquiv R n (posGen R n n k)).IsSymm :=
  fastMatrixEquiv_posGen_transpose R n k

end GeneratorSymmetry

/-! ### 5. Algorithm complexity analysis -/

section Complexity

/-- Number of scalar additions and subtractions in one step of `clifftArray` on `Cl(n + 1, n + 1)`:
four butterfly combinations `A₀₀ + A₁₁`, `A₀₁ + A₁₀`, `A₀₁ - A₁₀`, `A₀₀ - A₁₁` of length `4 ^ n`. -/
def clifftAddSubCount (n : ℕ) : ℕ := 4 * 4 ^ n

/-- Defining formula for `clifftAddSubCount`. -/
theorem clifftAddSubCount_def (n : ℕ) : clifftAddSubCount n = 4 * 4 ^ n := rfl

/-- Number of scalar sign flips in one step of `clifftArray` on `Cl(n + 1, n + 1)`:
two parity involutions of length `4 ^ n`. -/
def clifftParityFlipCount (n : ℕ) : ℕ := 2 * 4 ^ n

/-- Defining formula for `clifftParityFlipCount`. -/
theorem clifftParityFlipCount_def (n : ℕ) : clifftParityFlipCount n = 2 * 4 ^ n := rfl

/-- Total operation count `C_n` of the forward fast Clifford transform `clifftArray` on `Cl(n, n)`,
satisfying `C_0 = 0` and `C_{n+1} = 6 · 4^n + 4 C_n`. -/
def clifftOpCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => 6 * 4 ^ n + 4 * clifftOpCount n

@[simp] theorem clifftOpCount_zero : clifftOpCount 0 = 0 := rfl
@[simp] theorem clifftOpCount_succ (n : ℕ) :
    clifftOpCount (n + 1) = 6 * 4 ^ n + 4 * clifftOpCount n := rfl

/-- Number of recursive subproblem operations in one step of `clifftArray` on `Cl(n + 1, n + 1)`:
four recursive calls on `Cl(n, n)`. -/
def clifftRecursiveCount (n : ℕ) : ℕ := 4 * clifftOpCount n

/-- Defining formula for `clifftRecursiveCount`. -/
theorem clifftRecursiveCount_def (n : ℕ) : clifftRecursiveCount n = 4 * clifftOpCount n := rfl

/-- Decomposition of `clifftOpCount (n + 1)` into additions/subtractions, parity sign flips, and
four recursive subproblem calls. -/
theorem clifftOpCount_succ_decomposition (n : ℕ) :
    clifftAddSubCount n + clifftParityFlipCount n + clifftRecursiveCount n =
      clifftOpCount (n + 1) := by
  rw [clifftAddSubCount_def, clifftParityFlipCount_def, clifftRecursiveCount_def,
    clifftOpCount_succ]
  ring

/-- Exact natural-number identity `4 * clifftOpCount n = 6 * n * 4 ^ n`. -/
theorem clifftOpCount_eq_mul (n : ℕ) : 4 * clifftOpCount n = 6 * n * 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [clifftOpCount_succ, mul_add, ih, pow_succ]
    ring

/-- Exact closed form `clifftOpCount (n + 1) = 6 * (n + 1) * 4 ^ n`. -/
theorem clifftOpCount_succ_eq (n : ℕ) : clifftOpCount (n + 1) = 6 * (n + 1) * 4 ^ n := by
  rw [clifftOpCount_succ, clifftOpCount_eq_mul]
  ring

/-- Exact real closed form `(clifftOpCount n : ℝ) = (3 / 2) * n * 4 ^ n`. -/
theorem clifftOpCount_real_eq (n : ℕ) :
    (clifftOpCount n : ℝ) = (3 / 2 : ℝ) * (n : ℝ) * (4 : ℝ) ^ n := by
  have h : (4 : ℝ) * (clifftOpCount n : ℝ) = 6 * (n : ℝ) * (4 : ℝ) ^ n := by
    exact_mod_cast clifftOpCount_eq_mul n
  linarith

/-- Asymptotic equivalence `clifftOpCount (n + 1) ~ 6 * n * 4 ^ n` as `n → ∞`. -/
theorem clifftOpCount_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n ↦ (clifftOpCount (n + 1) : ℝ))
      (fun n ↦ 6 * (n : ℝ) * (4 : ℝ) ^ n) := by
  have hlin : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (n : ℝ) + 1) (fun n : ℕ ↦ (n : ℝ)) :=
    Asymptotics.IsEquivalent.refl.add_const_of_norm_tendsto_atTop
      (tendsto_norm_atTop_atTop.comp (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop))
  have hmul := (Asymptotics.IsEquivalent.refl (l := Filter.atTop) (u := fun _ : ℕ ↦ (6 : ℝ))).mul
    (hlin.mul (Asymptotics.IsEquivalent.refl (l := Filter.atTop)
      (u := fun n : ℕ ↦ (4 : ℝ) ^ n)))
  refine (hmul.congr_left (Filter.Eventually.of_forall fun n ↦ ?_)).congr_right
    (Filter.Eventually.of_forall fun n ↦ ?_)
  · rw [clifftOpCount_succ_eq]
    push_cast
    simp [mul_assoc]
  · simp [mul_assoc]

/-- Big-O complexity bound `clifftOpCount n = O(n * 4 ^ n)`. -/
theorem clifftOpCount_isBigO :
    (fun n ↦ (clifftOpCount n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) * (4 : ℝ) ^ n := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3 / 2, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [clifftOpCount_real_eq]
  have hnonneg : 0 ≤ (n : ℝ) * (4 : ℝ) ^ n := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnonneg]
  ring_nf
  rfl

/-- Big-O complexity bound `clifftOpCount n = O(log(4 ^ n) * 4 ^ n)` in the multivector size
`N = 4 ^ n`. -/
theorem clifftOpCount_isBigO_log :
    (fun n ↦ (clifftOpCount n : ℝ)) =O[Filter.atTop]
      fun n ↦ Real.log ((4 : ℝ) ^ n) * (4 : ℝ) ^ n := by
  have hlog : (fun n : ℕ ↦ (n : ℝ) * (4 : ℝ) ^ n) =O[Filter.atTop]
      fun n ↦ Real.log ((4 : ℝ) ^ n) * (4 : ℝ) ^ n := by
    rw [Asymptotics.isBigO_iff]
    have hpos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    refine ⟨(Real.log 4)⁻¹, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.log_pow]
    have hn : 0 ≤ (n : ℝ) * (4 : ℝ) ^ n := by positivity
    have hr : 0 ≤ (n : ℝ) * Real.log 4 * (4 : ℝ) ^ n := by positivity
    rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg hr]
    have hmul : (Real.log 4)⁻¹ * ((n : ℝ) * Real.log 4 * (4 : ℝ) ^ n) =
        (n : ℝ) * (4 : ℝ) ^ n := by
      field_simp [hpos.ne']
    rw [hmul]
  exact clifftOpCount_isBigO.trans hlog

/-- Operation count of the inverse fast Clifford transform `iclifftArray` on `Cl(n, n)`. -/
def iclifftOpCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => 6 * 4 ^ n + 4 * iclifftOpCount n

@[simp] theorem iclifftOpCount_zero : iclifftOpCount 0 = 0 := rfl
@[simp] theorem iclifftOpCount_succ (n : ℕ) :
    iclifftOpCount (n + 1) = 6 * 4 ^ n + 4 * iclifftOpCount n := rfl

/-- The inverse fast Clifford transform has the exact same operation count as the forward
transform. -/
theorem iclifftOpCount_eq_clifftOpCount (n : ℕ) : iclifftOpCount n = clifftOpCount n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iclifftOpCount_succ, clifftOpCount_succ, ih]

end Complexity

end Papers.arxiv_2410_06103
