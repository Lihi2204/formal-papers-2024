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

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2410_06103.FastTransform

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity Automorphism, Imaginary-Axis Reflection, and Reversal

Formalization of Section 3.1 (parity automorphism `α`, entrywise XOR-weight parity formula,
imaginary-axis reflection `β`, 3-step recursive matrix algorithm, and complexity bounds) and
Section 3.2 (block transposition identity, representation-transpose formula, fast Clifford reversal,
and complexity bound) of Gleb Rumyantsev, *"Fast matrix representation for Clifford algebras"*
(`arXiv:2410.06103`), together with non-degenerate intended-domain instantiations on `Cl(2, 2)`,
`Cl(3, 3)`, and `Cl(2, 2)` over `ZMod 3`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_06103.parityAut_rightSpinor`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_parityAut_rightSpinor`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_parityAut_blocks`:
  recursive right-spinor and block action of the parity automorphism `α`.
- `Papers.arxiv_2410_06103.parityFlipMatrix`,
  `Papers.arxiv_2410_06103.popcount_blockIndexEquiv_xor`,
  `Papers.arxiv_2410_06103.parityFlipMatrix_assembleBlocks`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_parityAut_eq`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_parityAut_apply`,
  `Papers.arxiv_2410_06103.parityFlipOpCount`,
  `Papers.arxiv_2410_06103.parityFlipOpCount_isBigO`:
  entrywise sign-flip operator `(-1) ^ (i.val ^^^ j.val).popcount`, MSB XOR-weight splitting,
  agreement with `fastMatrixEquiv R n (parityAut R n n a)`, and `O(4 ^ n)` complexity bound.
- `Papers.arxiv_2410_06103.imagFlipAut_rightSpinor`,
  `Papers.arxiv_2410_06103.imagFlipAut_bladeQuarter`,
  `Papers.arxiv_2410_06103.imagFlipMatrix`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_imagFlipAut_eq`,
  `Papers.arxiv_2410_06103.imagFlipMatrixAlgEquiv`,
  `Papers.arxiv_2410_06103.imagFlipOpCount`,
  `Papers.arxiv_2410_06103.imagFlipOpCount_eq_mul`,
  `Papers.arxiv_2410_06103.imagFlipOpCount_succ_eq`,
  `Papers.arxiv_2410_06103.imagFlipOpCount_isBigO`:
  action of the imaginary-axis reflection `β` on right spinors and blade quarters, 3-step
  recursive matrix reflection operator `imagFlipMatrix` as an involutive matrix `R`-algebra
  automorphism, agreement with `imagFlipAut`, and `O(n * 4 ^ n)` complexity bound.
- `Papers.arxiv_2410_06103.reversalOp_rightSpinor`,
  `Papers.arxiv_2410_06103.reversalOp_bladeQuarter`,
  `Papers.arxiv_2410_06103.imagFlipAut_reversalOp_rightSpinor`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_transpose_eq`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_reversalOp_eq`,
  `Papers.arxiv_2410_06103.reversalOpCount`,
  `Papers.arxiv_2410_06103.reversalOpCount_isBigO`:
  Clifford reversal `a*` on right spinors and blade quarters, matrix transposition law
  `(F_n a)ᵀ = F_n (β (a*))`, fast reversal algorithm `F_n (a*) = imagFlipMatrix R n ((F_n a)ᵀ)`,
  and `O(n * 4 ^ n)` reversal complexity bound.
- `Papers.arxiv_2410_06103.sampleCl22`, `Papers.arxiv_2410_06103.sampleCl33`,
  `Papers.arxiv_2410_06103.sampleCl22ZMod3`:
  concrete non-degenerate witnesses and verified matrix identities in `SplitClifford ℝ 2 2`,
  `SplitClifford ℝ 3 3`, and `SplitClifford (ZMod 3) 2 2`.

## Source correspondence

- Section 3.1 (`clifft.tex`, lines 569–597):
  - Equation `(572)`: `parityAut_rightSpinor`.
  - Equations `(576)`–`(587)`: `fastMatrixEquiv_parityAut_rightSpinor`,
    `fastMatrixEquiv_parityAut_blocks`.
  - Equation `(591)` and `O(4^n)` bound: `parityFlipMatrix`, `popcount_blockIndexEquiv_xor`,
    `parityFlipMatrix_assembleBlocks`, `fastMatrixEquiv_parityAut_eq`,
    `fastMatrixEquiv_parityAut_apply`, `parityFlipOpCount`, `parityFlipOpCount_isBigO`.
- Section 3.1 (`clifft.tex`, lines 598–653):
  - Equation `(605)`: `imagFlipAut_rightSpinor`, `imagFlipAut_bladeQuarter`.
  - Equations `(610)`–`(649)`: `imagFlipMatrix`, `imagFlipMatrix_zero`, `imagFlipMatrix_succ`,
    `imagFlipMatrix_assembleBlocks`, `fastMatrixEquiv_imagFlipAut_eq`, `imagFlipMatrixAlgEquiv`.
  - Equation `(650)`: `imagFlipOpCount`, `imagFlipOpCount_eq_mul`, `imagFlipOpCount_succ_eq`,
    `imagFlipOpCount_isBigO`.
- Section 3.2 (`clifft.tex`, lines 655–689):
  - Equations `(660)`–`(672)`: `reversalOp_rightSpinor`, `reversalOp_bladeQuarter`,
    `imagFlipAut_reversalOp_rightSpinor`.
  - Equations `(678)` and `(683)`: `fastMatrixEquiv_transpose_eq`, `fastMatrixEquiv_reversalOp_eq`.
  - Line `686`: `reversalOpCount`, `reversalOpCount_isBigO`.
-/

@[expose] public section

namespace Papers.arxiv_2410_06103

open scoped Matrix

/-! ### 1. Section 3.1: Parity automorphism `α` on blocks and matrix entries -/

section ParityAutomorphism

/-- Action of `parityAut` on a right-spinor decomposition `rightSpinor R p q a0p a1p a0m a1m`. -/
@[simp]
theorem parityAut_rightSpinor (R : Type*) [CommRing R] [Invertible (2 : R)] (p q : ℕ)
    (a0p a1p a0m a1m : SplitClifford R p q) :
    parityAut R (p + 1) (q + 1) (rightSpinor R p q a0p a1p a0m a1m) =
      rightSpinor R p q (parityAut R p q a0p) (-parityAut R p q a1p)
        (parityAut R p q a0m) (-parityAut R p q a1m) := by
  simp only [rightSpinor_def, map_add, map_mul, parityAut_projPos, parityAut_projNeg,
    parityAut_posGen, parityAut_embedSplit, map_neg, mul_neg, neg_mul]

/-- Action of `parityAut` on a blade-quarter decomposition `bladeQuarter R p q A00 A01 A10 A11`. -/
@[simp]
theorem parityAut_bladeQuarter (R : Type*) [CommRing R] (p q : ℕ)
    (A00 A01 A10 A11 : SplitClifford R p q) :
    parityAut R (p + 1) (q + 1) (bladeQuarter R p q A00 A01 A10 A11) =
      bladeQuarter R p q (parityAut R p q A00) (-parityAut R p q A01)
        (-parityAut R p q A10) (parityAut R p q A11) := by
  simp only [bladeQuarter_def, map_add, map_mul, parityAut_embedSplit, parityAut_posGen,
    parityAut_negGen, map_neg, neg_mul, mul_neg, neg_neg]

/-- Action of `parityAut` on a left-spinor decomposition `leftSpinor R p q b0p b1p b0m b1m`. -/
@[simp]
theorem parityAut_leftSpinor (R : Type*) [CommRing R] [Invertible (2 : R)] (p q : ℕ)
    (b0p b1p b0m b1m : SplitClifford R p q) :
    parityAut R (p + 1) (q + 1) (leftSpinor R p q b0p b1p b0m b1m) =
      leftSpinor R p q (parityAut R p q b0p) (-parityAut R p q b1p)
        (parityAut R p q b0m) (-parityAut R p q b1m) := by
  simp only [leftSpinor_def, map_add, map_mul, parityAut_projPos, parityAut_projNeg,
    parityAut_posGen, parityAut_embedSplit, map_neg, mul_neg, neg_mul]

/-- Matrix representation of `parityAut R (n + 1) (n + 1)` on a right-spinor element. -/
theorem fastMatrixEquiv_parityAut_rightSpinor (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (a0p a1p a0m a1m : SplitClifford R n n) :
    fastMatrixEquiv R (n + 1)
        (parityAut R (n + 1) (n + 1) (rightSpinor R n n a0p a1p a0m a1m)) =
      assembleBlocks R
        (fastMatrixEquiv R n (parityAut R n n a0p))
        (-fastMatrixEquiv R n a1p)
        (-fastMatrixEquiv R n (parityAut R n n a1m))
        (fastMatrixEquiv R n a0m) := by
  simp only [parityAut_rightSpinor, fastMatrixEquiv_rightSpinor, map_neg, parityAut_parityAut]

/-- Block decomposition of `fastMatrixEquiv R (n + 1) (parityAut R (n + 1) (n + 1) a)` in
terms of the `2 × 2` blocks of `stepMatrixEquiv R n n a`. -/
theorem fastMatrixEquiv_parityAut_blocks (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (a : SplitClifford R (n + 1) (n + 1)) :
    fastMatrixEquiv R (n + 1) (parityAut R (n + 1) (n + 1) a) =
      assembleBlocks R
        (fastMatrixEquiv R n (parityAut R n n (stepMatrixEquiv R n n a 0 0)))
        (-fastMatrixEquiv R n (parityAut R n n (stepMatrixEquiv R n n a 0 1)))
        (-fastMatrixEquiv R n (parityAut R n n (stepMatrixEquiv R n n a 1 0)))
        (fastMatrixEquiv R n (parityAut R n n (stepMatrixEquiv R n n a 1 1))) := by
  obtain ⟨⟨a0p, a1p, a0m, a1m⟩, rfl, _⟩ := existsUnique_rightSpinor R n n a
  rw [fastMatrixEquiv_parityAut_rightSpinor]
  simp

/-- Entrywise parity-flip operator on `2 ^ n × 2 ^ n` matrices, multiplying entry `(i, j)` by
`(-1) ^ (i.val ^^^ j.val).popcount`. -/
def parityFlipMatrix (R : Type*) [CommRing R] {n : ℕ}
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  Matrix.of fun i j ↦ (-1) ^ (i.val ^^^ j.val).popcount * M i j

/-- Defining formula for `parityFlipMatrix`. -/
theorem parityFlipMatrix_def (R : Type*) [CommRing R] {n : ℕ}
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    parityFlipMatrix R M =
      Matrix.of fun i j ↦ (-1) ^ (i.val ^^^ j.val).popcount * M i j := rfl

/-- Entrywise evaluation of `parityFlipMatrix`. -/
@[simp]
theorem parityFlipMatrix_apply (R : Type*) [CommRing R] {n : ℕ}
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (i j : Fin (2 ^ n)) :
    parityFlipMatrix R M i j = (-1) ^ (i.val ^^^ j.val).popcount * M i j := rfl

/-- On `1 × 1` matrices (`n = 0`), `parityFlipMatrix R` is the identity. -/
@[simp]
theorem parityFlipMatrix_zero_dim (R : Type*) [CommRing R]
    (M : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) R) :
    parityFlipMatrix R M = M := by
  ext i j
  have hi : i = 0 := Fin.ext (by omega)
  have hj : j = 0 := Fin.ext (by omega)
  subst hi hj
  simp

/-- `parityFlipMatrix` commutes with matrix addition. -/
@[simp]
theorem parityFlipMatrix_add (R : Type*) [CommRing R] {n : ℕ}
    (M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    parityFlipMatrix R (M + N) = parityFlipMatrix R M + parityFlipMatrix R N := by
  ext i j; simp [mul_add]

/-- `parityFlipMatrix` commutes with matrix subtraction. -/
@[simp]
theorem parityFlipMatrix_sub (R : Type*) [CommRing R] {n : ℕ}
    (M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    parityFlipMatrix R (M - N) = parityFlipMatrix R M - parityFlipMatrix R N := by
  ext i j; simp [mul_sub]

/-- `parityFlipMatrix` commutes with matrix negation. -/
@[simp]
theorem parityFlipMatrix_neg (R : Type*) [CommRing R] {n : ℕ}
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    parityFlipMatrix R (-M) = -parityFlipMatrix R M := by
  ext i j; simp

/-- `parityFlipMatrix` commutes with scalar multiplication. -/
@[simp]
theorem parityFlipMatrix_smul {S R : Type*} [CommRing R] [SMul S R] [IsScalarTower S R R]
    {n : ℕ} (s : S) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    parityFlipMatrix R (s • M) = s • parityFlipMatrix R M := by
  ext i j; simp [mul_smul_comm]

/-- `parityFlipMatrix` maps the zero matrix to zero. -/
@[simp]
theorem parityFlipMatrix_zero (R : Type*) [CommRing R] {n : ℕ} :
    parityFlipMatrix R (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) = 0 := by
  ext i j; simp

/-- `parityFlipMatrix` is an involution. -/
@[simp]
theorem parityFlipMatrix_parityFlipMatrix (R : Type*) [CommRing R] {n : ℕ}
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    parityFlipMatrix R (parityFlipMatrix R M) = M := by
  ext i j
  simp only [parityFlipMatrix_apply, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- `parityFlipMatrix` commutes with matrix transposition. -/
@[simp]
theorem parityFlipMatrix_transpose (R : Type*) [CommRing R] {n : ℕ}
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    parityFlipMatrix R Mᵀ = (parityFlipMatrix R M)ᵀ := by
  ext i j
  simp [Nat.xor_comm]

private lemma notMem_equivBitIndices_of_lt_two_pow {m n : ℕ} (hm : m < 2 ^ n) :
    n ∉ Finset.equivBitIndices m := by
  simp only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices]
  rw [Nat.testBit_eq_false_of_lt hm]
  exact Bool.false_ne_true

private lemma equivBitIndices_add_two_pow_of_lt {m n : ℕ} (hm : m < 2 ^ n) :
    Finset.equivBitIndices (m + 2 ^ n) = insert n (Finset.equivBitIndices m) := by
  have hland : m &&& 2 ^ n = 0 := by
    rw [Nat.eq_iff_testBit_eq]
    intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkn : n = k
    · subst hkn; simp [Nat.testBit_eq_false_of_lt hm]
    · simp [hkn]
  have hpow : Finset.equivBitIndices (2 ^ n) = {n} := by
    ext k
    simp [Finset.equivBitIndices_apply, eq_comm]
  rw [Nat.add_eq_lor_iff.mpr hland, Finset.equivBitIndices_lor, hpow, Finset.union_singleton]

private lemma symmDiff_insert_right_of_notMem {α : Type*} [DecidableEq α]
    {s t : Finset α} {a : α} (has : a ∉ s) (hat : a ∉ t) :
    symmDiff s (insert a t) = insert a (symmDiff s t) := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert]
  by_cases hx : x = a
  · subst hx; simp [has, hat]
  · simp [hx]

private lemma symmDiff_insert_insert {α : Type*} [DecidableEq α]
    {s t : Finset α} {a : α} (has : a ∉ s) (hat : a ∉ t) :
    symmDiff (insert a s) (insert a t) = symmDiff s t := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert]
  by_cases hx : x = a
  · subst hx; simp [has, hat]
  · simp [hx]

/-- Hamming weight of the bitwise XOR of two MSB-indexed block indices splits into the MSB
comparison bit plus the Hamming weight of the low-bit XOR. -/
theorem popcount_blockIndexEquiv_xor (n : ℕ) (b₁ b₂ : Fin 2) (r c : Fin (2 ^ n)) :
    ((blockIndexEquiv n (b₁, r) : ℕ) ^^^ (blockIndexEquiv n (b₂, c) : ℕ)).popcount =
      (if b₁ = b₂ then 0 else 1) + (r.val ^^^ c.val).popcount := by
  rw [val_blockIndexEquiv, val_blockIndexEquiv]
  fin_cases b₁ <;> fin_cases b₂
  · simp
  · have hr : n ∉ Finset.equivBitIndices r.val := notMem_equivBitIndices_of_lt_two_pow r.isLt
    have hc : n ∉ Finset.equivBitIndices c.val := notMem_equivBitIndices_of_lt_two_pow c.isLt
    have hnot : n ∉ symmDiff (Finset.equivBitIndices r.val) (Finset.equivBitIndices c.val) := by
      simp only [Finset.mem_symmDiff, hr, hc, not_false_eq_true, and_true, or_self]
    have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
    rw [ite_eq_right hne]
    simp only [mul_zero, add_zero, mul_one]
    rw [Nat.popcount_def, Nat.popcount_def, Finset.equivBitIndices_xor,
      Finset.equivBitIndices_xor, equivBitIndices_add_two_pow_of_lt c.isLt,
      symmDiff_insert_right_of_notMem hr hc, Finset.card_insert_of_notMem hnot, add_comm]
  · have hr : n ∉ Finset.equivBitIndices r.val := notMem_equivBitIndices_of_lt_two_pow r.isLt
    have hc : n ∉ Finset.equivBitIndices c.val := notMem_equivBitIndices_of_lt_two_pow c.isLt
    have hnot : n ∉ symmDiff (Finset.equivBitIndices c.val) (Finset.equivBitIndices r.val) := by
      simp only [Finset.mem_symmDiff, hr, hc, not_false_eq_true, and_true, or_self]
    have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
    rw [ite_eq_right hne]
    simp only [mul_one, mul_zero, add_zero]
    rw [Nat.popcount_def, Nat.popcount_def, Finset.equivBitIndices_xor,
      Finset.equivBitIndices_xor, symmDiff_comm, equivBitIndices_add_two_pow_of_lt r.isLt,
      symmDiff_insert_right_of_notMem hc hr, Finset.card_insert_of_notMem hnot,
      symmDiff_comm, add_comm]
  · have hr : n ∉ Finset.equivBitIndices r.val := notMem_equivBitIndices_of_lt_two_pow r.isLt
    have hc : n ∉ Finset.equivBitIndices c.val := notMem_equivBitIndices_of_lt_two_pow c.isLt
    simp only [mul_one, ite_true, zero_add]
    rw [Nat.popcount_def, Nat.popcount_def, Finset.equivBitIndices_xor,
      Finset.equivBitIndices_xor, equivBitIndices_add_two_pow_of_lt r.isLt,
      equivBitIndices_add_two_pow_of_lt c.isLt, symmDiff_insert_insert hr hc]

/-- Block decomposition of `parityFlipMatrix` on `assembleBlocks R B00 B01 B10 B11`. -/
@[simp]
theorem parityFlipMatrix_assembleBlocks (R : Type*) [CommRing R] {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    parityFlipMatrix R (assembleBlocks R B00 B01 B10 B11) =
      assembleBlocks R (parityFlipMatrix R B00) (-parityFlipMatrix R B01)
        (-parityFlipMatrix R B10) (parityFlipMatrix R B11) := by
  ext i j
  obtain ⟨⟨b₁, r⟩, rfl⟩ := (blockIndexEquiv n).surjective i
  obtain ⟨⟨b₂, c⟩, rfl⟩ := (blockIndexEquiv n).surjective j
  rw [parityFlipMatrix_apply, popcount_blockIndexEquiv_xor, pow_add, mul_assoc]
  fin_cases b₁ <;> fin_cases b₂ <;> simp

/-- `parityFlipMatrix R` fixes the identity matrix. -/
@[simp]
theorem parityFlipMatrix_one (R : Type*) [CommRing R] {n : ℕ} :
    parityFlipMatrix R (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) = 1 := by
  induction n with
  | zero => exact parityFlipMatrix_zero_dim R 1
  | succ n ih =>
    rw [← assembleBlocks_one R, parityFlipMatrix_assembleBlocks, ih, parityFlipMatrix_zero,
      neg_zero]

/-- `parityFlipMatrix R` is multiplicative on `2 ^ n × 2 ^ n` matrices. -/
theorem parityFlipMatrix_mul (R : Type*) [CommRing R] {n : ℕ}
    (M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    parityFlipMatrix R (M * N) = parityFlipMatrix R M * parityFlipMatrix R N := by
  induction n with
  | zero =>
    rw [parityFlipMatrix_zero_dim, parityFlipMatrix_zero_dim, parityFlipMatrix_zero_dim]
  | succ n ih =>
    rw [← assembleBlocks_block R M, ← assembleBlocks_block R N, assembleBlocks_mul,
      parityFlipMatrix_assembleBlocks, parityFlipMatrix_assembleBlocks,
      parityFlipMatrix_assembleBlocks, assembleBlocks_mul]
    simp only [parityFlipMatrix_add, ih, neg_mul, mul_neg, neg_neg, ← neg_add]

/-- Matrix representation of `parityAut R n n a` agrees with `parityFlipMatrix R` applied to
`fastMatrixEquiv R n a`. -/
theorem fastMatrixEquiv_parityAut_eq (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (a : SplitClifford R n n) :
    fastMatrixEquiv R n (parityAut R n n a) = parityFlipMatrix R (fastMatrixEquiv R n a) := by
  induction n with
  | zero =>
    rw [parityFlipMatrix_zero_dim]
    conv_lhs =>
      rw [splitCliffordZero_eq_algebraMap R a, AlgEquiv.commutes,
        ← splitCliffordZero_eq_algebraMap R a]
  | succ n ih =>
    rw [fastMatrixEquiv_parityAut_blocks, ih, ih, ih, ih, ← parityFlipMatrix_assembleBlocks,
      ← fastMatrixEquiv_succ_apply]

/-- Entrywise XOR-popcount parity formula for the matrix representation of `parityAut R n n a`:
`(F_n (α a)) i j = (-1) ^ (i.val ^^^ j.val).popcount * (F_n a) i j`. -/
theorem fastMatrixEquiv_parityAut_apply (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (a : SplitClifford R n n) (i j : Fin (2 ^ n)) :
    (fastMatrixEquiv R n (parityAut R n n a)) i j =
      (-1) ^ (i.val ^^^ j.val).popcount * (fastMatrixEquiv R n a) i j := by
  rw [fastMatrixEquiv_parityAut_eq, parityFlipMatrix_apply]

/-- Operation count of `parityFlipMatrix` on `2 ^ n × 2 ^ n` matrices: one sign weight per
matrix entry (`4 ^ n`). -/
def parityFlipOpCount (n : ℕ) : ℕ := 4 ^ n

/-- Defining formula for `parityFlipOpCount`. -/
theorem parityFlipOpCount_def (n : ℕ) : parityFlipOpCount n = 4 ^ n := rfl

/-- Exact real value of `parityFlipOpCount n`. -/
theorem parityFlipOpCount_real_eq (n : ℕ) : (parityFlipOpCount n : ℝ) = (4 : ℝ) ^ n := by
  rw [parityFlipOpCount_def]
  push_cast
  rfl

/-- Big-O complexity bound `parityFlipOpCount n = O(4 ^ n)`. -/
theorem parityFlipOpCount_isBigO :
    (fun n ↦ (parityFlipOpCount n : ℝ)) =O[Filter.atTop] fun n ↦ (4 : ℝ) ^ n := by
  simpa only [parityFlipOpCount_real_eq] using
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ (4 : ℝ) ^ n) Filter.atTop)

end ParityAutomorphism

/-! ### 2. Section 3.1: Imaginary-axis reflection `β` and 3-step matrix algorithm -/

section ImaginaryFlip

/-- Action of `imagFlipAut` on a right-spinor decomposition `rightSpinor R p q a0p a1p a0m a1m`. -/
@[simp]
theorem imagFlipAut_rightSpinor (R : Type*) [CommRing R] [Invertible (2 : R)] (p q : ℕ)
    (a0p a1p a0m a1m : SplitClifford R p q) :
    imagFlipAut R (p + 1) (q + 1) (rightSpinor R p q a0p a1p a0m a1m) =
      rightSpinor R p q (imagFlipAut R p q a0m) (imagFlipAut R p q a1m)
        (imagFlipAut R p q a0p) (imagFlipAut R p q a1p) := by
  simp only [rightSpinor_def, map_add, map_mul, imagFlipAut_projPos, imagFlipAut_projNeg,
    imagFlipAut_posGen, imagFlipAut_embedSplit]
  abel

/-- Action of `imagFlipAut` on a blade-quarter decomposition
`bladeQuarter R p q A00 A01 A10 A11`. -/
@[simp]
theorem imagFlipAut_bladeQuarter (R : Type*) [CommRing R] (p q : ℕ)
    (A00 A01 A10 A11 : SplitClifford R p q) :
    imagFlipAut R (p + 1) (q + 1) (bladeQuarter R p q A00 A01 A10 A11) =
      bladeQuarter R p q (imagFlipAut R p q A00) (imagFlipAut R p q A01)
        (-imagFlipAut R p q A10) (-imagFlipAut R p q A11) := by
  simp only [bladeQuarter_def, map_add, map_mul, imagFlipAut_embedSplit, imagFlipAut_posGen,
    imagFlipAut_negGen, map_neg, neg_mul, mul_neg]

/-- Matrix representation of `imagFlipAut R (n + 1) (n + 1)` on a right-spinor element. -/
theorem fastMatrixEquiv_imagFlipAut_rightSpinor (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (a0p a1p a0m a1m : SplitClifford R n n) :
    fastMatrixEquiv R (n + 1)
        (imagFlipAut R (n + 1) (n + 1) (rightSpinor R n n a0p a1p a0m a1m)) =
      assembleBlocks R
        (fastMatrixEquiv R n (imagFlipAut R n n a0m))
        (fastMatrixEquiv R n (parityAut R n n (imagFlipAut R n n a1m)))
        (fastMatrixEquiv R n (imagFlipAut R n n a1p))
        (fastMatrixEquiv R n (parityAut R n n (imagFlipAut R n n a0p))) := by
  rw [imagFlipAut_rightSpinor, fastMatrixEquiv_rightSpinor]

/-- Three-step recursive imaginary-axis reflection operator on `2 ^ n × 2 ^ n` matrices:
at step `n + 1`, (1) exchange quarters `(M₁₁, M₁₀, M₀₁, M₀₀)`, (2) apply `parityFlipMatrix R`
to each quarter, and (3) recursively apply `imagFlipMatrix R n` to each quarter. -/
def imagFlipMatrix (R : Type*) [CommRing R] :
    (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R
  | 0 => id
  | n + 1 => fun M ↦
    assembleBlocks R
      (imagFlipMatrix R n (parityFlipMatrix R (block11 M)))
      (imagFlipMatrix R n (parityFlipMatrix R (block10 M)))
      (imagFlipMatrix R n (parityFlipMatrix R (block01 M)))
      (imagFlipMatrix R n (parityFlipMatrix R (block00 M)))

/-- Base-case evaluation of `imagFlipMatrix` at `n = 0`. -/
@[simp]
theorem imagFlipMatrix_zero (R : Type*) [CommRing R]
    (M : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) R) :
    imagFlipMatrix R 0 M = M := rfl

/-- Recursive step evaluation of `imagFlipMatrix` at `n + 1`. -/
theorem imagFlipMatrix_succ (R : Type*) [CommRing R] (n : ℕ)
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R) :
    imagFlipMatrix R (n + 1) M =
      assembleBlocks R
        (imagFlipMatrix R n (parityFlipMatrix R (block11 M)))
        (imagFlipMatrix R n (parityFlipMatrix R (block10 M)))
        (imagFlipMatrix R n (parityFlipMatrix R (block01 M)))
        (imagFlipMatrix R n (parityFlipMatrix R (block00 M))) := rfl

/-- Action of `imagFlipMatrix R (n + 1)` on a block-assembled matrix
`assembleBlocks R B00 B01 B10 B11`. -/
@[simp]
theorem imagFlipMatrix_assembleBlocks (R : Type*) [CommRing R] (n : ℕ)
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    imagFlipMatrix R (n + 1) (assembleBlocks R B00 B01 B10 B11) =
      assembleBlocks R
        (imagFlipMatrix R n (parityFlipMatrix R B11))
        (imagFlipMatrix R n (parityFlipMatrix R B10))
        (imagFlipMatrix R n (parityFlipMatrix R B01))
        (imagFlipMatrix R n (parityFlipMatrix R B00)) := by
  simp [imagFlipMatrix_succ]

/-- `imagFlipMatrix R n` commutes with matrix addition. -/
@[simp]
theorem imagFlipMatrix_add (R : Type*) [CommRing R] (n : ℕ)
    (M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    imagFlipMatrix R n (M + N) = imagFlipMatrix R n M + imagFlipMatrix R n N := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← assembleBlocks_block R M, ← assembleBlocks_block R N, assembleBlocks_add,
      imagFlipMatrix_assembleBlocks, imagFlipMatrix_assembleBlocks,
      imagFlipMatrix_assembleBlocks, assembleBlocks_add]
    simp only [parityFlipMatrix_add, ih]

/-- `imagFlipMatrix R n` commutes with matrix negation. -/
@[simp]
theorem imagFlipMatrix_neg (R : Type*) [CommRing R] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    imagFlipMatrix R n (-M) = -imagFlipMatrix R n M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← assembleBlocks_block R M, assembleBlocks_neg, imagFlipMatrix_assembleBlocks,
      imagFlipMatrix_assembleBlocks, assembleBlocks_neg]
    simp only [parityFlipMatrix_neg, ih]

/-- `imagFlipMatrix R n` commutes with `parityFlipMatrix R`. -/
theorem imagFlipMatrix_parityFlipMatrix (R : Type*) [CommRing R] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    imagFlipMatrix R n (parityFlipMatrix R M) = parityFlipMatrix R (imagFlipMatrix R n M) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← assembleBlocks_block R M, parityFlipMatrix_assembleBlocks,
      imagFlipMatrix_assembleBlocks, imagFlipMatrix_assembleBlocks,
      parityFlipMatrix_assembleBlocks]
    simp only [parityFlipMatrix_neg, parityFlipMatrix_parityFlipMatrix, imagFlipMatrix_neg, ih]

/-- `imagFlipMatrix R n` is an involution. -/
@[simp]
theorem imagFlipMatrix_imagFlipMatrix (R : Type*) [CommRing R] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    imagFlipMatrix R n (imagFlipMatrix R n M) = M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← assembleBlocks_block R M, imagFlipMatrix_assembleBlocks,
      imagFlipMatrix_assembleBlocks]
    simp only [← imagFlipMatrix_parityFlipMatrix, ih, parityFlipMatrix_parityFlipMatrix]

/-- `imagFlipMatrix R n` commutes with matrix subtraction. -/
@[simp]
theorem imagFlipMatrix_sub (R : Type*) [CommRing R] (n : ℕ)
    (M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    imagFlipMatrix R n (M - N) = imagFlipMatrix R n M - imagFlipMatrix R n N := by
  rw [sub_eq_add_neg, imagFlipMatrix_add, imagFlipMatrix_neg, ← sub_eq_add_neg]

/-- `imagFlipMatrix R n` commutes with scalar multiplication. -/
@[simp]
theorem imagFlipMatrix_smul {S R : Type*} [CommRing R] [SMul S R] [IsScalarTower S R R]
    (n : ℕ) (s : S) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    imagFlipMatrix R n (s • M) = s • imagFlipMatrix R n M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← assembleBlocks_block R M, assembleBlocks_smul, imagFlipMatrix_assembleBlocks,
      imagFlipMatrix_assembleBlocks, assembleBlocks_smul]
    simp only [parityFlipMatrix_smul, ih]

/-- `imagFlipMatrix R n` maps the zero matrix to zero. -/
@[simp]
theorem imagFlipMatrix_zero_matrix (R : Type*) [CommRing R] (n : ℕ) :
    imagFlipMatrix R n (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← assembleBlocks_zero R, imagFlipMatrix_assembleBlocks, parityFlipMatrix_zero, ih]

/-- `imagFlipMatrix R n` fixes the identity matrix. -/
@[simp]
theorem imagFlipMatrix_one (R : Type*) [CommRing R] (n : ℕ) :
    imagFlipMatrix R n (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← assembleBlocks_one R, imagFlipMatrix_assembleBlocks, parityFlipMatrix_one,
      parityFlipMatrix_zero, ih, imagFlipMatrix_zero_matrix]

/-- `imagFlipMatrix R n` is multiplicative on `2 ^ n × 2 ^ n` matrices. -/
theorem imagFlipMatrix_mul (R : Type*) [CommRing R] (n : ℕ)
    (M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    imagFlipMatrix R n (M * N) = imagFlipMatrix R n M * imagFlipMatrix R n N := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← assembleBlocks_block R M, ← assembleBlocks_block R N, assembleBlocks_mul,
      imagFlipMatrix_assembleBlocks, imagFlipMatrix_assembleBlocks,
      imagFlipMatrix_assembleBlocks, assembleBlocks_mul]
    simp only [parityFlipMatrix_add, parityFlipMatrix_mul, imagFlipMatrix_add, ih, add_comm]

/-- `imagFlipMatrix R n` commutes with matrix transposition. -/
@[simp]
theorem imagFlipMatrix_transpose (R : Type*) [CommRing R] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    imagFlipMatrix R n Mᵀ = (imagFlipMatrix R n M)ᵀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← assembleBlocks_block R M, assembleBlocks_transpose, imagFlipMatrix_assembleBlocks,
      imagFlipMatrix_assembleBlocks, assembleBlocks_transpose]
    simp only [parityFlipMatrix_transpose, ih]

/-- Matrix representation of `imagFlipAut R n n a` agrees with `imagFlipMatrix R n` applied to
`fastMatrixEquiv R n a`. -/
theorem fastMatrixEquiv_imagFlipAut_eq (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (a : SplitClifford R n n) :
    fastMatrixEquiv R n (imagFlipAut R n n a) = imagFlipMatrix R n (fastMatrixEquiv R n a) := by
  induction n with
  | zero =>
    rw [imagFlipMatrix_zero]
    conv_lhs =>
      rw [splitCliffordZero_eq_algebraMap R a, AlgEquiv.commutes,
        ← splitCliffordZero_eq_algebraMap R a]
  | succ n ih =>
    obtain ⟨⟨a0p, a1p, a0m, a1m⟩, rfl, _⟩ := existsUnique_rightSpinor R n n a
    rw [fastMatrixEquiv_imagFlipAut_rightSpinor, fastMatrixEquiv_rightSpinor,
      imagFlipMatrix_assembleBlocks]
    simp only [← fastMatrixEquiv_parityAut_eq, parityAut_parityAut,
      parityAut_imagFlipAut, ih]

/-- `imagFlipMatrix R n` packaged as an involutive `R`-algebra automorphism of
`Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R`. -/
def imagFlipMatrixAlgEquiv (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R ≃ₐ[R] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R where
  toFun := imagFlipMatrix R n
  invFun := imagFlipMatrix R n
  left_inv := imagFlipMatrix_imagFlipMatrix R n
  right_inv := imagFlipMatrix_imagFlipMatrix R n
  map_mul' := imagFlipMatrix_mul R n
  map_add' := imagFlipMatrix_add R n
  commutes' r := by
    rw [← AlgEquiv.commutes (fastMatrixEquiv R n), ← fastMatrixEquiv_imagFlipAut_eq,
      AlgEquiv.commutes]

/-- Application of `imagFlipMatrixAlgEquiv R n` agrees with `imagFlipMatrix R n`. -/
@[simp]
theorem imagFlipMatrixAlgEquiv_apply (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    imagFlipMatrixAlgEquiv R n M = imagFlipMatrix R n M := rfl

/-- Inverse application of `imagFlipMatrixAlgEquiv R n` agrees with `imagFlipMatrix R n`. -/
@[simp]
theorem imagFlipMatrixAlgEquiv_symm_apply (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    (imagFlipMatrixAlgEquiv R n).symm M = imagFlipMatrix R n M := rfl

/-- Operation count recurrence `imagFlipOpCount` of the 3-step recursive matrix reflection
`imagFlipMatrix`: `0 ↦ 0` and `n + 1 ↦ 4 ^ n + 4 * imagFlipOpCount n`. -/
def imagFlipOpCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 ^ n + 4 * imagFlipOpCount n

/-- Base-case operation count `imagFlipOpCount 0 = 0`. -/
@[simp]
theorem imagFlipOpCount_zero : imagFlipOpCount 0 = 0 := rfl

/-- Recursive step operation count `imagFlipOpCount (n + 1) = 4 ^ n + 4 * imagFlipOpCount n`. -/
@[simp]
theorem imagFlipOpCount_succ (n : ℕ) :
    imagFlipOpCount (n + 1) = 4 ^ n + 4 * imagFlipOpCount n := rfl

/-- Exact natural-number identity `4 * imagFlipOpCount n = n * 4 ^ n`. -/
theorem imagFlipOpCount_eq_mul (n : ℕ) : 4 * imagFlipOpCount n = n * 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [imagFlipOpCount_succ, mul_add, ih, pow_succ]
    ring

/-- Exact closed form `imagFlipOpCount (n + 1) = (n + 1) * 4 ^ n`. -/
theorem imagFlipOpCount_succ_eq (n : ℕ) : imagFlipOpCount (n + 1) = (n + 1) * 4 ^ n := by
  rw [imagFlipOpCount_succ, imagFlipOpCount_eq_mul]
  ring

/-- Exact real closed form `(imagFlipOpCount n : ℝ) = (1 / 4 : ℝ) * (n : ℝ) * (4 : ℝ) ^ n`. -/
theorem imagFlipOpCount_real_eq (n : ℕ) :
    (imagFlipOpCount n : ℝ) = (1 / 4 : ℝ) * (n : ℝ) * (4 : ℝ) ^ n := by
  have h : (4 : ℝ) * (imagFlipOpCount n : ℝ) = (n : ℝ) * (4 : ℝ) ^ n := by
    exact_mod_cast imagFlipOpCount_eq_mul n
  linarith

/-- Big-O complexity bound `imagFlipOpCount n = O(n * 4 ^ n)`. -/
theorem imagFlipOpCount_isBigO :
    (fun n ↦ (imagFlipOpCount n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) * (4 : ℝ) ^ n := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / 4, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [imagFlipOpCount_real_eq]
  have hnonneg : 0 ≤ (n : ℝ) * (4 : ℝ) ^ n := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnonneg]
  ring_nf
  rfl

end ImaginaryFlip

/-! ### 3. Section 3.2: Transposition and Clifford reversal -/

section TranspositionAndReversal

/-- Action of Clifford reversal `reversalOp` on a right-spinor decomposition
`rightSpinor R p q a0p a1p a0m a1m`. -/
@[simp]
theorem reversalOp_rightSpinor (R : Type*) [CommRing R] [Invertible (2 : R)] (p q : ℕ)
    (a0p a1p a0m a1m : SplitClifford R p q) :
    reversalOp R (p + 1) (q + 1) (rightSpinor R p q a0p a1p a0m a1m) =
      rightSpinor R p q (reversalOp R p q a0m)
        (parityAut R p q (reversalOp R p q a1p))
        (reversalOp R p q a0p)
        (parityAut R p q (reversalOp R p q a1m)) := by
  simp only [rightSpinor_def, map_add, reversalOp_mul, reversalOp_projPos, reversalOp_projNeg,
    reversalOp_posGen, reversalOp_embedSplit]
  have h0p : embedSplit R p q (reversalOp R p q a0p) * projNeg R p q =
      projNeg R p q * embedSplit R p q (reversalOp R p q a0p) :=
    (projNeg_mul_embedSplit R p q _).symm
  have h0m : embedSplit R p q (reversalOp R p q a0m) * projPos R p q =
      projPos R p q * embedSplit R p q (reversalOp R p q a0m) :=
    (projPos_mul_embedSplit R p q _).symm
  have h1p : embedSplit R p q (reversalOp R p q a1p) *
      (posGen R (p + 1) (q + 1) (Fin.last p) * projNeg R p q) =
      projPos R p q * posGen R (p + 1) (q + 1) (Fin.last p) *
        embedSplit R p q (parityAut R p q (reversalOp R p q a1p)) := by
    rw [posGen_last_mul_projNeg, ← mul_assoc, ← projPos_mul_embedSplit,
      mul_assoc (projPos R p q), embed_mul_posGen_last, ← mul_assoc]
  have h1m : embedSplit R p q (reversalOp R p q a1m) *
      (posGen R (p + 1) (q + 1) (Fin.last p) * projPos R p q) =
      projNeg R p q * posGen R (p + 1) (q + 1) (Fin.last p) *
        embedSplit R p q (parityAut R p q (reversalOp R p q a1m)) := by
    rw [posGen_last_mul_projPos, ← mul_assoc, ← projNeg_mul_embedSplit,
      mul_assoc (projNeg R p q), embed_mul_posGen_last, ← mul_assoc]
  rw [h0p, h0m, h1p, h1m]
  abel

/-- Action of Clifford reversal `reversalOp` on a blade-quarter decomposition
`bladeQuarter R p q A00 A01 A10 A11`. -/
@[simp]
theorem reversalOp_bladeQuarter (R : Type*) [CommRing R] (p q : ℕ)
    (A00 A01 A10 A11 : SplitClifford R p q) :
    reversalOp R (p + 1) (q + 1) (bladeQuarter R p q A00 A01 A10 A11) =
      bladeQuarter R p q (reversalOp R p q A00)
        (parityAut R p q (reversalOp R p q A01))
        (parityAut R p q (reversalOp R p q A10))
        (-reversalOp R p q A11) := by
  simp only [bladeQuarter_def, map_add, reversalOp_mul, reversalOp_posGen, reversalOp_negGen,
    reversalOp_embedSplit, map_neg, mul_neg]
  rw [embed_mul_posGen_last, embed_mul_negGen_last]
  have h11 : embedSplit R p q (reversalOp R p q A11) *
      (posGen R (p + 1) (q + 1) (Fin.last p) * negGen R (p + 1) (q + 1) (Fin.last q)) =
      -(negGen R (p + 1) (q + 1) (Fin.last q) * posGen R (p + 1) (q + 1) (Fin.last p) *
        embedSplit R p q (reversalOp R p q A11)) := by
    rw [posGen_mul_negGen, mul_neg, ← mul_assoc, embed_mul_negGen_last, mul_assoc,
      embed_mul_posGen_last, parityAut_parityAut, ← mul_assoc]
  rw [h11, ← sub_eq_add_neg]

/-- Representation-transpose involution `imagFlipAut ∘ reversalOp` on `rightSpinor` acts by
applying `imagFlipAut ∘ reversalOp` componentwise and passing from right spinors to left spinors. -/
theorem imagFlipAut_reversalOp_rightSpinor (R : Type*) [CommRing R] [Invertible (2 : R)]
    (p q : ℕ) (a0p a1p a0m a1m : SplitClifford R p q) :
    imagFlipAut R (p + 1) (q + 1)
        (reversalOp R (p + 1) (q + 1) (rightSpinor R p q a0p a1p a0m a1m)) =
      leftSpinor R p q
        (imagFlipAut R p q (reversalOp R p q a0p))
        (imagFlipAut R p q (reversalOp R p q a1p))
        (imagFlipAut R p q (reversalOp R p q a0m))
        (imagFlipAut R p q (reversalOp R p q a1m)) := by
  rw [reversalOp_rightSpinor, imagFlipAut_rightSpinor, leftSpinor_eq_rightSpinor,
    parityAut_imagFlipAut, parityAut_imagFlipAut]

/-- Matrix transpose identity `(fastMatrixEquiv R n a)ᵀ =
fastMatrixEquiv R n (imagFlipAut R n n (reversalOp R n n a))`. -/
theorem fastMatrixEquiv_transpose_eq (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (a : SplitClifford R n n) :
    (fastMatrixEquiv R n a)ᵀ =
      fastMatrixEquiv R n (imagFlipAut R n n (reversalOp R n n a)) := by
  induction n with
  | zero =>
    have ha : a = algebraMap R (SplitClifford R 0 0) (splitCliffordZeroEquiv R a) :=
      splitCliffordZero_eq_algebraMap R a
    conv_lhs => rw [ha]
    conv_rhs => rw [ha]
    simp only [reversalOp_algebraMap, AlgEquiv.commutes]
    ext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi hj
    rfl
  | succ n ih =>
    obtain ⟨c, ha, _⟩ := existsUnique_rightSpinor R n n a
    rcases c with ⟨a0p, a1p, a0m, a1m⟩
    dsimp only at ha
    rw [ha, fastMatrixEquiv_rightSpinor, assembleBlocks_transpose, ih, ih, ih, ih]
    simp only [← parityAut_reversalOp, ← parityAut_imagFlipAut]
    rw [← fastMatrixEquiv_leftSpinor, ← imagFlipAut_reversalOp_rightSpinor]

/-- Fast Clifford reversal formula `fastMatrixEquiv R n (reversalOp R n n a) =
imagFlipMatrix R n ((fastMatrixEquiv R n a)ᵀ)`. -/
theorem fastMatrixEquiv_reversalOp_eq (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : ℕ) (a : SplitClifford R n n) :
    fastMatrixEquiv R n (reversalOp R n n a) =
      imagFlipMatrix R n ((fastMatrixEquiv R n a)ᵀ) := by
  rw [fastMatrixEquiv_transpose_eq, ← fastMatrixEquiv_imagFlipAut_eq, imagFlipAut_imagFlipAut]

/-- Operation count of fast matrix reversal `F_n(a*) = imagFlipMatrix R n ((F_n a)ᵀ)`,
accounting for the `4 ^ n` matrix transposition step plus `imagFlipOpCount n`. -/
def reversalOpCount (n : ℕ) : ℕ := 4 ^ n + imagFlipOpCount n

/-- Defining formula for `reversalOpCount`. -/
theorem reversalOpCount_def (n : ℕ) : reversalOpCount n = 4 ^ n + imagFlipOpCount n := rfl

/-- `imagFlipOpCount n` is bounded above by `reversalOpCount n`. -/
theorem imagFlipOpCount_le_reversalOpCount (n : ℕ) :
    imagFlipOpCount n ≤ reversalOpCount n :=
  Nat.le_add_left _ _

/-- Big-O complexity bound `reversalOpCount n = O(n * 4 ^ n)`. -/
theorem reversalOpCount_isBigO :
    (fun n ↦ (reversalOpCount n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) * (4 : ℝ) ^ n := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5 / 4, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have h4 : (4 : ℝ) * (reversalOpCount n : ℝ) = (n : ℝ) * (4 : ℝ) ^ n + 4 * (4 : ℝ) ^ n := by
    have hnat : 4 * reversalOpCount n = n * 4 ^ n + 4 * 4 ^ n := by
      rw [reversalOpCount_def, mul_add, imagFlipOpCount_eq_mul]
      ring
    exact_mod_cast hnat
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_nn : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
  have hle : (reversalOpCount n : ℝ) ≤ (5 / 4 : ℝ) * ((n : ℝ) * (4 : ℝ) ^ n) := by
    have h1 : 4 * (4 : ℝ) ^ n ≤ 4 * ((n : ℝ) * (4 : ℝ) ^ n) := by nlinarith
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hle

end TranspositionAndReversal

/-! ### 4. Non-degenerate intended-domain instantiations -/

noncomputable section IntendedDomainInstantiations

/-- Invertibility of `2` in `ZMod 3`. -/
local instance instInvertibleTwoZModThree : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩

private lemma assembleBlocks_entry_00 {R : Type*} {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (r c : Fin (2 ^ n)) :
    assembleBlocks R B00 B01 B10 B11 (blockIndexEquiv n (0, r)) (blockIndexEquiv n (0, c)) =
      B00 r c := by simp

private lemma assembleBlocks_entry_01 {R : Type*} {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (r c : Fin (2 ^ n)) :
    assembleBlocks R B00 B01 B10 B11 (blockIndexEquiv n (0, r)) (blockIndexEquiv n (1, c)) =
      B01 r c := by simp

private lemma assembleBlocks_entry_10 {R : Type*} {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (r c : Fin (2 ^ n)) :
    assembleBlocks R B00 B01 B10 B11 (blockIndexEquiv n (1, r)) (blockIndexEquiv n (0, c)) =
      B10 r c := by simp

private lemma assembleBlocks_entry_11 {R : Type*} {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) (r c : Fin (2 ^ n)) :
    assembleBlocks R B00 B01 B10 B11 (blockIndexEquiv n (1, r)) (blockIndexEquiv n (1, c)) =
      B11 r c := by simp

private lemma fastMatrixEquiv_posGen_two_zero (R : Type*) [CommRing R] [Invertible (2 : R)] :
    fastMatrixEquiv R 2 (posGen R 2 2 0) =
      assembleBlocks R
        (assembleBlocks R (0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) R) 1 1 0)
        0 0
        (-assembleBlocks R (0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) R) 1 1 0) := by
  have h0 : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
  have h1 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h0, fastMatrixEquiv_posGen_castSucc, h1, fastMatrixEquiv_posGen_last]

private lemma fastMatrixEquiv_negGen_two_zero (R : Type*) [CommRing R] [Invertible (2 : R)] :
    fastMatrixEquiv R 2 (negGen R 2 2 0) =
      assembleBlocks R
        (assembleBlocks R (0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) R) 1 (-1) 0)
        0 0
        (-assembleBlocks R (0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) R) 1 (-1) 0) := by
  have h0 : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
  have h1 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h0, fastMatrixEquiv_negGen_castSucc, h1, fastMatrixEquiv_negGen_last]

private lemma fastMatrixEquiv_posGen_two_one (R : Type*) [CommRing R] [Invertible (2 : R)] :
    fastMatrixEquiv R 2 (posGen R 2 2 1) =
      assembleBlocks R (0 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) R) 1 1 0 := by
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h1, fastMatrixEquiv_posGen_last]

private lemma fastMatrixEquiv_negGen_two_one (R : Type*) [CommRing R] [Invertible (2 : R)] :
    fastMatrixEquiv R 2 (negGen R 2 2 1) =
      assembleBlocks R (0 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) R) 1 (-1) 0 := by
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  rw [h1, fastMatrixEquiv_negGen_last]

/-- Non-degenerate multivector witness in `Cl(2, 2)` combining scalar, `1`-vector, and `3`-blade
components. -/
def sampleCl22 : SplitClifford ℝ 2 2 :=
  1 + 2 • posGen ℝ 2 2 0 - 3 • negGen ℝ 2 2 1 +
    5 • (posGen ℝ 2 2 0 * negGen ℝ 2 2 0 * posGen ℝ 2 2 1)

/-- Defining formula for `sampleCl22`. -/
theorem sampleCl22_def :
    sampleCl22 =
      1 + 2 • posGen ℝ 2 2 0 - 3 • negGen ℝ 2 2 1 +
        5 • (posGen ℝ 2 2 0 * negGen ℝ 2 2 0 * posGen ℝ 2 2 1) := rfl

private lemma fastMatrixEquiv_sampleCl22_blocks :
    fastMatrixEquiv ℝ 2 sampleCl22 =
      assembleBlocks ℝ
        (assembleBlocks ℝ (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℝ)
          ((2 : ℕ) • 1) ((2 : ℕ) • 1) 1)
        (assembleBlocks ℝ (-((3 : ℕ) • (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℝ)) +
          (5 : ℕ) • (-1)) 0 0 (-((3 : ℕ) • 1) + (5 : ℕ) • 1))
        (assembleBlocks ℝ ((3 : ℕ) • (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℝ) +
          (5 : ℕ) • (-1)) 0 0 ((3 : ℕ) • 1 + (5 : ℕ) • (-1 * -1)))
        (assembleBlocks ℝ (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℝ)
          (-((2 : ℕ) • 1)) (-((2 : ℕ) • 1)) 1) := by
  rw [sampleCl22_def, map_add, map_sub, map_add, map_one, map_nsmul, map_nsmul, map_nsmul,
    map_mul, map_mul, fastMatrixEquiv_posGen_two_zero, fastMatrixEquiv_negGen_two_zero,
    fastMatrixEquiv_posGen_two_one, fastMatrixEquiv_negGen_two_one]
  rw [← assembleBlocks_one ℝ, ← assembleBlocks_one ℝ]
  simp only [assembleBlocks_mul, assembleBlocks_neg, assembleBlocks_smul, assembleBlocks_add,
    assembleBlocks_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero,
    zero_sub, neg_zero, neg_neg, smul_zero, smul_neg]

/-- Entry `(0, 0)` of `fastMatrixEquiv ℝ 2 sampleCl22` equals `1`. -/
theorem fastMatrixEquiv_sampleCl22_entry_zero_zero :
    (fastMatrixEquiv ℝ 2 sampleCl22) 0 0 = 1 := by
  have hi : (0 : Fin 4) = blockIndexEquiv 1 (0, blockIndexEquiv 0 (0, 0)) := rfl
  rw [fastMatrixEquiv_sampleCl22_blocks, hi, assembleBlocks_entry_00, assembleBlocks_entry_00]
  rfl

/-- Entry `(0, 2)` of `fastMatrixEquiv ℝ 2 sampleCl22` equals `-8`. -/
theorem fastMatrixEquiv_sampleCl22_entry_zero_two :
    (fastMatrixEquiv ℝ 2 sampleCl22) 0 2 = -8 := by
  have hi : (0 : Fin 4) = blockIndexEquiv 1 (0, blockIndexEquiv 0 (0, 0)) := rfl
  have hj : (2 : Fin 4) = blockIndexEquiv 1 (1, blockIndexEquiv 0 (0, 0)) := rfl
  rw [fastMatrixEquiv_sampleCl22_blocks, hi, hj, assembleBlocks_entry_01, assembleBlocks_entry_00]
  simp only [Matrix.add_apply, Matrix.neg_apply, smul_neg, nsmul_one]
  rw [show ((3 : ℕ) : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℝ) 0 0 = 3 from rfl,
    show ((5 : ℕ) : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℝ) 0 0 = 5 from rfl]
  norm_num

/-- `fastMatrixEquiv ℝ 2 sampleCl22` is nonzero. -/
theorem fastMatrixEquiv_sampleCl22_ne_zero :
    fastMatrixEquiv ℝ 2 sampleCl22 ≠ 0 := by
  intro h
  have h0 := congrArg (fun M ↦ M 0 0) h
  rw [fastMatrixEquiv_sampleCl22_entry_zero_zero, Matrix.zero_apply] at h0
  norm_num at h0

/-- `sampleCl22` is a nonzero element of `SplitClifford ℝ 2 2`. -/
theorem sampleCl22_ne_zero : sampleCl22 ≠ 0 := by
  intro h
  apply fastMatrixEquiv_sampleCl22_ne_zero
  rw [h, map_zero]

/-- Verification of the matrix transpose identity and entrywise parity formula on `sampleCl22`. -/
theorem fastMatrixEquiv_sampleCl22_identities :
    (fastMatrixEquiv ℝ 2 sampleCl22)ᵀ =
        fastMatrixEquiv ℝ 2 (imagFlipAut ℝ 2 2 (reversalOp ℝ 2 2 sampleCl22)) ∧
      (fastMatrixEquiv ℝ 2 (parityAut ℝ 2 2 sampleCl22)) 0 2 = 8 := by
  refine ⟨fastMatrixEquiv_transpose_eq ℝ 2 sampleCl22, ?_⟩
  rw [fastMatrixEquiv_parityAut_apply, fastMatrixEquiv_sampleCl22_entry_zero_two]
  have hpop : ((0 : Fin 4).val ^^^ (2 : Fin 4).val).popcount = 1 := by
    rw [show (0 : Fin 4).val ^^^ (2 : Fin 4).val = 2 ^ 1 from rfl, Nat.popcount_two_pow]
  rw [hpop]
  norm_num

/-- Non-degenerate multivector witness in `Cl(3, 3)` combining `1`-vector and `2`-blade
components. -/
def sampleCl33 : SplitClifford ℝ 3 3 :=
  3 • posGen ℝ 3 3 2 + 7 • (negGen ℝ 3 3 0 * posGen ℝ 3 3 1)

/-- Defining formula for `sampleCl33`. -/
theorem sampleCl33_def :
    sampleCl33 = 3 • posGen ℝ 3 3 2 + 7 • (negGen ℝ 3 3 0 * posGen ℝ 3 3 1) := rfl

/-- Entry `(0, 4)` of `fastMatrixEquiv ℝ 3 sampleCl33` equals `3`. -/
theorem fastMatrixEquiv_sampleCl33_entry_zero_four :
    (fastMatrixEquiv ℝ 3 sampleCl33) 0 4 = 3 := by
  have hp2 : (2 : Fin 3) = Fin.last 2 := rfl
  have hn0 : (0 : Fin 3) = Fin.castSucc 0 := rfl
  have hp1 : (1 : Fin 3) = Fin.castSucc 1 := rfl
  rw [sampleCl33_def, map_add, map_nsmul, map_nsmul, map_mul, hp2, hn0, hp1,
    fastMatrixEquiv_posGen_last, fastMatrixEquiv_negGen_castSucc, fastMatrixEquiv_posGen_castSucc,
    assembleBlocks_mul, assembleBlocks_smul, assembleBlocks_smul, assembleBlocks_add]
  have hi : (0 : Fin 8) = blockIndexEquiv 2 (0, 0) := rfl
  have hj : (4 : Fin 8) = blockIndexEquiv 2 (1, 0) := rfl
  rw [hi, hj, assembleBlocks_entry_01]
  simp only [mul_zero, zero_mul, add_zero, smul_zero, Matrix.add_apply, nsmul_one]
  rw [show ((3 : ℕ) : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℝ) 0 0 = 3 from rfl]
  norm_num

/-- `fastMatrixEquiv ℝ 3 sampleCl33` is nonzero. -/
theorem fastMatrixEquiv_sampleCl33_ne_zero :
    fastMatrixEquiv ℝ 3 sampleCl33 ≠ 0 := by
  intro h
  have h0 := congrArg (fun M ↦ M 0 4) h
  rw [fastMatrixEquiv_sampleCl33_entry_zero_four, Matrix.zero_apply] at h0
  norm_num at h0

/-- `sampleCl33` is a nonzero element of `SplitClifford ℝ 3 3`. -/
theorem sampleCl33_ne_zero : sampleCl33 ≠ 0 := by
  intro h
  apply fastMatrixEquiv_sampleCl33_ne_zero
  rw [h, map_zero]

/-- Verification of `fastMatrixEquiv_reversalOp_eq` on `sampleCl33`. -/
theorem fastMatrixEquiv_sampleCl33_reversalOp :
    fastMatrixEquiv ℝ 3 (reversalOp ℝ 3 3 sampleCl33) =
      imagFlipMatrix ℝ 3 ((fastMatrixEquiv ℝ 3 sampleCl33)ᵀ) :=
  fastMatrixEquiv_reversalOp_eq ℝ 3 sampleCl33

/-- Non-degenerate multivector witness in `SplitClifford (ZMod 3) 2 2` over the characteristic-`3`
finite field `ZMod 3`. -/
def sampleCl22ZMod3 : SplitClifford (ZMod 3) 2 2 :=
  1 + 2 • posGen (ZMod 3) 2 2 0 + negGen (ZMod 3) 2 2 1

/-- Defining formula for `sampleCl22ZMod3`. -/
theorem sampleCl22ZMod3_def :
    sampleCl22ZMod3 =
      1 + 2 • posGen (ZMod 3) 2 2 0 + negGen (ZMod 3) 2 2 1 := rfl

/-- Entry `(0, 0)` of `fastMatrixEquiv (ZMod 3) 2 sampleCl22ZMod3` equals `1`. -/
theorem fastMatrixEquiv_sampleCl22ZMod3_entry_zero_zero :
    (fastMatrixEquiv (ZMod 3) 2 sampleCl22ZMod3) 0 0 = 1 := by
  rw [sampleCl22ZMod3_def, map_add, map_add, map_one, map_nsmul,
    fastMatrixEquiv_posGen_two_zero, fastMatrixEquiv_negGen_two_one]
  rw [← assembleBlocks_one (ZMod 3)]
  simp only [assembleBlocks_smul, assembleBlocks_add, add_zero]
  have hi : (0 : Fin 4) = blockIndexEquiv 1 (0, blockIndexEquiv 0 (0, 0)) := rfl
  rw [hi, assembleBlocks_entry_00, Matrix.add_apply, Matrix.one_apply_eq,
    assembleBlocks_entry_00]
  simp

/-- `fastMatrixEquiv (ZMod 3) 2 sampleCl22ZMod3` is nonzero. -/
theorem fastMatrixEquiv_sampleCl22ZMod3_ne_zero :
    fastMatrixEquiv (ZMod 3) 2 sampleCl22ZMod3 ≠ 0 := by
  intro h
  have h0 := congrArg (fun M ↦ M 0 0) h
  rw [fastMatrixEquiv_sampleCl22ZMod3_entry_zero_zero, Matrix.zero_apply] at h0
  revert h0
  decide

/-- `sampleCl22ZMod3` is a nonzero element of `SplitClifford (ZMod 3) 2 2`. -/
theorem sampleCl22ZMod3_ne_zero : sampleCl22ZMod3 ≠ 0 := by
  intro h
  apply fastMatrixEquiv_sampleCl22ZMod3_ne_zero
  rw [h, map_zero]

/-- In `SplitClifford (ZMod 3) 2 2`, positive generators represent symmetric matrices while
negative generators represent antisymmetric matrices that are not symmetric. -/
theorem zmod3_gen_symmetry (k : Fin 2) :
    (fastMatrixEquiv (ZMod 3) 2 (posGen (ZMod 3) 2 2 k)).IsSymm ∧
      ((fastMatrixEquiv (ZMod 3) 2 (negGen (ZMod 3) 2 2 k))ᵀ =
        -fastMatrixEquiv (ZMod 3) 2 (negGen (ZMod 3) 2 2 k) ∧
      ¬ (fastMatrixEquiv (ZMod 3) 2 (negGen (ZMod 3) 2 2 k)).IsSymm) := by
  refine ⟨isSymm_fastMatrixEquiv_posGen (ZMod 3) 2 k,
    fastMatrixEquiv_negGen_transpose (ZMod 3) 2 k, ?_⟩
  intro hsymm
  have htr := fastMatrixEquiv_negGen_transpose (ZMod 3) 2 k
  rw [hsymm.eq] at htr
  fin_cases k
  · have h01 : (fastMatrixEquiv (ZMod 3) 2 (negGen (ZMod 3) 2 2 0)) 0 1 = 1 := by
      rw [fastMatrixEquiv_negGen_two_zero]
      have hi : (0 : Fin 4) = blockIndexEquiv 1 (0, blockIndexEquiv 0 (0, 0)) := rfl
      have hj : (1 : Fin 4) = blockIndexEquiv 1 (0, blockIndexEquiv 0 (1, 0)) := rfl
      rw [hi, hj, assembleBlocks_entry_00, assembleBlocks_entry_01]
      rfl
    have heq : (fastMatrixEquiv (ZMod 3) 2 (negGen (ZMod 3) 2 2 0)) 0 1 =
        (-fastMatrixEquiv (ZMod 3) 2 (negGen (ZMod 3) 2 2 0)) 0 1 :=
      congrArg (fun M ↦ M 0 1) htr
    rw [Matrix.neg_apply, h01] at heq
    revert heq
    decide
  · have h02 : (fastMatrixEquiv (ZMod 3) 2 (negGen (ZMod 3) 2 2 1)) 0 2 = 1 := by
      rw [fastMatrixEquiv_negGen_two_one]
      have hi : (0 : Fin 4) = blockIndexEquiv 1 (0, blockIndexEquiv 0 (0, 0)) := rfl
      have hj : (2 : Fin 4) = blockIndexEquiv 1 (1, blockIndexEquiv 0 (0, 0)) := rfl
      rw [hi, hj, assembleBlocks_entry_01]
      rfl
    have heq : (fastMatrixEquiv (ZMod 3) 2 (negGen (ZMod 3) 2 2 1)) 0 2 =
        (-fastMatrixEquiv (ZMod 3) 2 (negGen (ZMod 3) 2 2 1)) 0 2 :=
      congrArg (fun M ↦ M 0 2) htr
    rw [Matrix.neg_apply, h02] at heq
    revert heq
    decide

end IntendedDomainInstantiations

end Papers.arxiv_2410_06103
