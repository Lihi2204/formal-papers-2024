/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Siron, Sean Molesky, "A Split
   Fast Fourier Transform Algorithm for Block Toeplitz Matrix-Vector Multiplication",
   arXiv:2406.17981 (v1), https://arxiv.org/abs/2406.17981. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17981.EvenOddDFT
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
import Mathlib.Tactic.Ring

/-!
# Multilevel Block Toeplitz Matrices and Circulant-Embedding DFT Representations

Dependent multilevel tensor indices `TensorIdx dims`, recursive `IsMultiBlockToeplitz dims T`
structure built directly on `Matrix.IsBlockToeplitz` from
`PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic`, negative-frequency DFT blocks
`blockCirculantNegFreq`, 1-level block Toeplitz `scaledDFT` / `scaledIDFT` factorization, and
multilevel block-circulant embedding frequency arrays.

## Main declarations

- `Papers.arxiv_2406_17981.TensorIdx`: nested Cartesian index type `Fin n₁ × ... × Fin n_d × Unit`
  for `dims : List ℕ`.
- `Papers.arxiv_2406_17981.IsMultiBlockToeplitz`: recursive multilevel block Toeplitz predicate
  using `Matrix.IsBlockToeplitz` at each level.
- `Papers.arxiv_2406_17981.blockCirculantNegFreq`: negative-exponent DFT block
  `∑ d, exp(-2πi k d / N) • B d`, satisfying `blockCirculantNegFreq B k = B_freq (-k)`.
- `Papers.arxiv_2406_17981.mulVec_blockToeplitz_eq_scaledDFT`: exact 1-level block Toeplitz
  matrix-vector product formula via `scaledDFT`, `blockCirculantNegFreq`, and `scaledIDFT`.
- `Papers.arxiv_2406_17981.mulVec_blockToeplitz_split_eq`: split even/odd 1-level block Toeplitz
  matrix-vector product via `phaseShiftDiag`, `mergeBranch1D`, `scaledDFT`, and `scaledIDFT`.
- `Papers.arxiv_2406_17981.toeplitzFullFreq`: multilevel `2n₁ × ... × 2n_d` DFT of the
  circulant-embedded block Toeplitz generator.
- `Papers.arxiv_2406_17981.splitToeplitzFreq`: decomposition of `toeplitzFullFreq` into `2 ^ d`
  parity-indexed frequency slices `T[bId] : TensorIdx dims → ℂ`.

## Source correspondence

- `toeMul.tex` (`arXiv:2406.17981v1`, Introduction lines 65–87,
  Section II.A lines 147–207, Section II.B lines 212–243, Section II.C lines 384–416):
  - Multilevel block Toeplitz structure: `TensorIdx`, `IsMultiBlockToeplitz`.
  - Iterative 1-level circulant embedding via FFT (`Eq. (85)`):
    `mulVec_blockToeplitz_eq_scaledDFT`.
  - Single-level split embedding + eager merge factorization: `mulVec_blockToeplitz_split_eq`.
  - Split Toeplitz frequency tables `T[bId]` (`2 ^ d` slices of size `s`):
    `toeplitzFullFreq`, `splitToeplitzFreq`.

## Formalization Notes

- None in this module.
-/

public section

open scoped BigOperators Matrix
open Complex

namespace Papers.arxiv_2406_17981

/-! ### 1. Multilevel tensor indices and `IsMultiBlockToeplitz` -/

/-- Nested product index type `Fin n₁ × ... × Fin n_d × Unit` for a `d`-level tensor with
dimensions `dims : List ℕ`. -/
@[expose] def TensorIdx : List ℕ → Type
  | [] => Unit
  | n :: dims => Fin n × TensorIdx dims

instance instFintypeTensorIdx : (dims : List ℕ) → Fintype (TensorIdx dims)
  | [] => inferInstanceAs (Fintype Unit)
  | n :: dims =>
      have : Fintype (TensorIdx dims) := instFintypeTensorIdx dims
      inferInstanceAs (Fintype (Fin n × TensorIdx dims))

instance instDecidableEqTensorIdx : (dims : List ℕ) → DecidableEq (TensorIdx dims)
  | [] => inferInstanceAs (DecidableEq Unit)
  | n :: dims =>
      have : DecidableEq (TensorIdx dims) := instDecidableEqTensorIdx dims
      inferInstanceAs (DecidableEq (Fin n × TensorIdx dims))

/-- Recursive multilevel block Toeplitz predicate on `Matrix (TensorIdx dims) (TensorIdx dims) R`:
for `dims = n :: rest`, `T` is `Matrix.IsBlockToeplitz` at outer level `n` and every `(i, j)`
block `fun a b ↦ T (i, a) (j, b)` satisfies `IsMultiBlockToeplitz rest`. -/
def IsMultiBlockToeplitz {R : Type*} :
    (dims : List ℕ) → Matrix (TensorIdx dims) (TensorIdx dims) R → Prop
  | [], _ => True
  | n :: dims, T =>
      Matrix.IsBlockToeplitz T ∧
        ∀ i j : Fin n, IsMultiBlockToeplitz dims (Matrix.of fun a b ↦ T (i, a) (j, b))

theorem isMultiBlockToeplitz_nil {R : Type*} (T : Matrix (TensorIdx []) (TensorIdx []) R) :
    IsMultiBlockToeplitz [] T ↔ True := by
  simp [IsMultiBlockToeplitz]

theorem isMultiBlockToeplitz_cons {R : Type*} {n : ℕ} {dims : List ℕ}
    (T : Matrix (TensorIdx (n :: dims)) (TensorIdx (n :: dims)) R) :
    IsMultiBlockToeplitz (n :: dims) T ↔
      Matrix.IsBlockToeplitz T ∧
        ∀ i j : Fin n, IsMultiBlockToeplitz dims (Matrix.of fun a b ↦ T (i, a) (j, b)) := by
  rw [IsMultiBlockToeplitz]

theorem isMultiBlockToeplitz_zero {R : Type*} [Zero R] :
    ∀ dims : List ℕ, IsMultiBlockToeplitz dims (0 : Matrix (TensorIdx dims) (TensorIdx dims) R)
  | [] => by simp [isMultiBlockToeplitz_nil]
  | n :: dims => by
      rw [isMultiBlockToeplitz_cons]
      refine ⟨Matrix.isBlockToeplitz_zero, fun _ _ ↦ ?_⟩
      change IsMultiBlockToeplitz dims (0 : Matrix (TensorIdx dims) (TensorIdx dims) R)
      exact isMultiBlockToeplitz_zero dims

theorem IsMultiBlockToeplitz.add {R : Type*} [Add R] :
    ∀ {dims : List ℕ} {A B : Matrix (TensorIdx dims) (TensorIdx dims) R},
      IsMultiBlockToeplitz dims A → IsMultiBlockToeplitz dims B →
        IsMultiBlockToeplitz dims (A + B)
  | [], _, _, _, _ => by rw [isMultiBlockToeplitz_nil]; trivial
  | _ :: dims, A, B, hA, hB => by
      rw [isMultiBlockToeplitz_cons] at hA hB ⊢
      refine ⟨hA.1.add hB.1, fun i j ↦ ?_⟩
      have hsum : (Matrix.of fun a b ↦ (A + B) (i, a) (j, b)) =
          (Matrix.of fun a b ↦ A (i, a) (j, b)) + (Matrix.of fun a b ↦ B (i, a) (j, b)) := rfl
      rw [hsum]
      exact (hA.2 i j).add (hB.2 i j)

theorem IsMultiBlockToeplitz.smul {R S : Type*} [SMul S R] :
    ∀ {dims : List ℕ} (s : S) {A : Matrix (TensorIdx dims) (TensorIdx dims) R},
      IsMultiBlockToeplitz dims A → IsMultiBlockToeplitz dims (s • A)
  | [], _, _, _ => by rw [isMultiBlockToeplitz_nil]; trivial
  | _ :: dims, s, A, hA => by
      rw [isMultiBlockToeplitz_cons] at hA ⊢
      refine ⟨hA.1.smul s, fun i j ↦ ?_⟩
      have hsm : (Matrix.of fun a b ↦ (s • A) (i, a) (j, b)) =
          s • (Matrix.of fun a b ↦ A (i, a) (j, b)) := rfl
      rw [hsm]
      exact (hA.2 i j).smul s

theorem isMultiBlockToeplitz_sum {R ι : Type*} [AddCommMonoid R] (s : Finset ι) :
    ∀ (dims : List ℕ) (f : ι → Matrix (TensorIdx dims) (TensorIdx dims) R),
      (∀ x ∈ s, IsMultiBlockToeplitz dims (f x)) →
        IsMultiBlockToeplitz dims (∑ x ∈ s, f x) := by
  classical
  intro dims f hf
  induction s using Finset.induction_on with
  | empty => simpa using isMultiBlockToeplitz_zero dims
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

/-! ### 2. Negative-frequency DFT blocks and 1-level block Toeplitz splitting -/

/-- Negative-exponent DFT block `∑ d : Fin N, exp(-2πi k d / N) • B d` matching forward
`scaledDFT` (`-2πi`). -/
noncomputable def blockCirculantNegFreq {N : ℕ} {α β : Type*}
    (B : Fin N → Matrix α β ℂ) (k : Fin N) : Matrix α β ℂ :=
  ∑ d : Fin N, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) • B d

theorem blockCirculantNegFreq_def {N : ℕ} {α β : Type*}
    (B : Fin N → Matrix α β ℂ) (k : Fin N) :
    blockCirculantNegFreq B k =
      ∑ d : Fin N, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) • B d := by
  unfold blockCirculantNegFreq; rfl

theorem blockCirculantNegFreq_apply {N : ℕ} {α β : Type*}
    (B : Fin N → Matrix α β ℂ) (k : Fin N) (a : α) (b : β) :
    blockCirculantNegFreq B k a b =
      ∑ d : Fin N,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) * B d a b := by
  simp [blockCirculantNegFreq_def, Matrix.sum_apply]

theorem blockCirculantNegFreq_eq_neg {N : ℕ} [NeZero N] {α β : Type*}
    (B : Fin N → Matrix α β ℂ) (k : Fin N) :
    blockCirculantNegFreq B k = Matrix.blockCirculantFreq B (-k) := by
  rw [blockCirculantNegFreq_def, Matrix.blockCirculantFreq_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  by_cases hk : (k : ℕ) = 0
  · have hk0 : k = 0 := Fin.ext hk
    subst hk0
    simp
  · have hk_ne : k ≠ 0 := fun h ↦ hk (congrArg Fin.val h)
    have hneg : ((-k : Fin N) : ℕ) = N - k.1 := by
      rw [Fin.val_neg]; simp [hk_ne]
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [hneg, Nat.cast_sub (le_of_lt k.2)]
    have hdiff :
        2 * Real.pi * Complex.I * ((N : ℂ) - (k : ℂ)) * (d : ℂ) / (N : ℂ) =
          -2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ) +
            (d : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hN]
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- When `T` is `IsMultiBlockToeplitz (N :: dims)`, every negative-frequency block of its `2 * N`
circulant embedding is `IsMultiBlockToeplitz dims`. -/
theorem isMultiBlockToeplitz_blockCirculantNegFreq_embed {N : ℕ} {dims : List ℕ}
    {T : Matrix (TensorIdx (N :: dims)) (TensorIdx (N :: dims)) ℂ}
    (hT : IsMultiBlockToeplitz (N :: dims) T) (k : Fin (2 * N)) :
    IsMultiBlockToeplitz dims (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) k) := by
  rw [isMultiBlockToeplitz_cons] at hT
  rw [blockCirculantNegFreq_def]
  refine isMultiBlockToeplitz_sum Finset.univ dims _ fun d _ ↦ ?_
  refine IsMultiBlockToeplitz.smul _ ?_
  let T' : Matrix (Fin N × TensorIdx dims) (Fin N × TensorIdx dims) ℂ := T
  have hblk : Matrix.blockToeplitzEmbedBlocks T d = Matrix.blockToeplitzEmbedBlocks T' d := rfl
  rw [hblk, Matrix.blockToeplitzEmbedBlocks_def]
  by_cases hk : (d : ℕ) < N
  · simp only [hk, ↓reduceDIte]
    exact hT.2 ⟨d, hk⟩ ⟨0, Nat.zero_lt_of_lt hk⟩
  · by_cases hn : N < (d : ℕ)
    · simp only [hk, hn, ↓reduceDIte]
      exact hT.2 ⟨0, by omega⟩ ⟨2 * N - d, by omega⟩
    · simp only [hk, hn, ↓reduceDIte]
      exact isMultiBlockToeplitz_zero dims

/-- **1-level block Toeplitz FFT factorization**: for any `N ≥ 1` and block Toeplitz matrix
`T : Matrix (Fin N × α) (Fin N × β) ℂ`, `T *ᵥ x` equals the first-half projection of
`scaledIDFT (2 * N)` applied to `k ↦ B̂(k) *ᵥ (scaledDFT (2 * N) (zeroPad x) k)`. -/
theorem mulVec_blockToeplitz_eq_scaledDFT {N : ℕ} [NeZero N] {α β : Type*} [Fintype β]
    {T : Matrix (Fin N × α) (Fin N × β) ℂ} (hT : Matrix.IsBlockToeplitz T)
    (x : Fin N × β → ℂ) (i : Fin N) (a : α) :
    (T *ᵥ x) (i, a) =
      scaledIDFT (2 * N)
        (fun k ↦
          (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) k *ᵥ fun b ↦
            scaledDFT (2 * N) (fun q ↦ Matrix.zeroPadBlock x (q, b)) k) a)
        (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i) := by
  have : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have h2N_pos : 0 < 2 * N := Nat.mul_pos two_pos (NeZero.pos N)
  have hsqrt_ne : (Real.sqrt (2 * N : ℕ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr h2N_pos))
  have hsqrt_sq : (Real.sqrt (2 * N : ℕ) : ℂ) * ((Real.sqrt (2 * N : ℕ) : ℂ)⁻¹) = 1 :=
    mul_inv_cancel₀ hsqrt_ne
  rw [Matrix.mulVec_blockToeplitz_complex_eq_fft hT x i a]
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ k : Fin (2 * N),
        (Matrix.posDFTMatrix (2 * N))ᴴ (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i) k *
          (Matrix.blockCirculantFreq (Matrix.blockToeplitzEmbedBlocks T) k *ᵥ fun b ↦
            (Matrix.posDFTMatrix (2 * N) *ᵥ fun q ↦ Matrix.zeroPadBlock x (q, b)) k) a) =
      ∑ k : Fin (2 * N),
        (Matrix.posDFTMatrix (2 * N))ᴴ (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i) (-k) *
          (Matrix.blockCirculantFreq (Matrix.blockToeplitzEmbedBlocks T) (-k) *ᵥ fun b ↦
            (Matrix.posDFTMatrix (2 * N) *ᵥ fun q ↦ Matrix.zeroPadBlock x (q, b)) (-k)) a :=
    (Fintype.sum_equiv (Equiv.neg (Fin (2 * N))) _ _ fun _ ↦ rfl).symm
  rw [hsum, scaledIDFT_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos_conj :
      (Matrix.posDFTMatrix (2 * N))ᴴ (Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i) (-k) =
        ((Real.sqrt (2 * N : ℕ) : ℂ)⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
            ((Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i : Fin (2 * N)) : ℂ) /
            ((2 * N : ℕ) : ℂ)) := by
    rw [Matrix.conjTranspose_posDFTMatrix, Matrix.dftMatrix_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · have hneg : ((-k : Fin (2 * N)) : ℕ) = 2 * N - k.1 := by
        rw [Fin.val_neg]; simp [hk]
      have h2N : ((2 * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h2N_pos.ne'
      rw [hneg, Nat.cast_sub (le_of_lt k.isLt)]
      congr 1
      let iC : ℂ := ((Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i : Fin (2 * N)) : ℂ)
      let iZ : ℤ := -((Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i : ℕ) : ℤ)
      have hiZ : (iZ : ℂ) = -iC := by simp [iZ, iC]
      have hdiff :
          -2 * Real.pi * Complex.I * iC * (((2 * N : ℕ) : ℂ) - (k : ℂ)) / ((2 * N : ℕ) : ℂ) =
            2 * Real.pi * Complex.I * (k : ℂ) * iC / ((2 * N : ℕ) : ℂ) +
              (iZ : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hiZ]
        field_simp [h2N]
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hdft_neg : ∀ b : β,
      (Matrix.posDFTMatrix (2 * N) *ᵥ fun q ↦ Matrix.zeroPadBlock x (q, b)) (-k) =
        (Real.sqrt (2 * N : ℕ) : ℂ) *
          scaledDFT (2 * N) (fun q ↦ Matrix.zeroPadBlock x (q, b)) k := by
    intro b
    rw [scaledDFT_eq_dftMatrix_mulVec, ← mul_assoc, hsqrt_sq, one_mul]
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    rw [← Matrix.star_posDFTMatrix_apply, Matrix.dftMatrix_apply, Matrix.posDFTMatrix_apply]
    change (starRingEnd ℂ)
        (((Real.sqrt (2 * N : ℕ) : ℂ)⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (q : ℂ) / ((2 * N : ℕ) : ℂ))) =
      ((Real.sqrt (2 * N : ℕ) : ℂ)⁻¹) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (q : ℂ) / ((2 * N : ℕ) : ℂ))
    rw [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_natCast]
    ring
  simp_rw [hdft_neg, ← blockCirculantNegFreq_eq_neg]
  rw [hpos_conj]
  have hblk_smul :
      (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) k *ᵥ fun b ↦
          (Real.sqrt (2 * N : ℕ) : ℂ) *
            scaledDFT (2 * N) (fun q ↦ Matrix.zeroPadBlock x (q, b)) k) a =
        (Real.sqrt (2 * N : ℕ) : ℂ) *
          (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) k *ᵥ fun b ↦
            scaledDFT (2 * N) (fun q ↦ Matrix.zeroPadBlock x (q, b)) k) a := by
    have hfun :
        (fun b ↦ (Real.sqrt (2 * N : ℕ) : ℂ) *
          scaledDFT (2 * N) (fun q ↦ Matrix.zeroPadBlock x (q, b)) k) =
        (Real.sqrt (2 * N : ℕ) : ℂ) • fun b ↦
          scaledDFT (2 * N) (fun q ↦ Matrix.zeroPadBlock x (q, b)) k := rfl
    rw [hfun, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hblk_smul]
  rw [show (Real.sqrt (2 * N : ℕ) : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
        ((Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i : Fin (2 * N)) : ℂ) /
        ((2 * N : ℕ) : ℂ)) *
      ((Real.sqrt (2 * N : ℕ) : ℂ) *
        (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) k *ᵥ fun b ↦
          scaledDFT (2 * N) (fun q ↦ Matrix.zeroPadBlock x (q, b)) k) a) =
      ((Real.sqrt (2 * N : ℕ) : ℂ) * (Real.sqrt (2 * N : ℕ) : ℂ)⁻¹) *
        ((blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) k *ᵥ fun b ↦
          scaledDFT (2 * N) (fun q ↦ Matrix.zeroPadBlock x (q, b)) k) a *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
          ((Fin.castLE (Nat.le_mul_of_pos_left N two_pos) i : Fin (2 * N)) : ℂ) /
          ((2 * N : ℕ) : ℂ))) by ring,
    hsqrt_sq, one_mul]

/-- **Single-level split-FFT block Toeplitz factorization**: for any `N ≥ 1` and block Toeplitz
matrix `T : Matrix (Fin N × α) (Fin N × β) ℂ`, `T *ᵥ x` splits into even frequency blocks
`B̂(2k)` acting on `scaledDFT N x` and odd frequency blocks `B̂(2k + 1)` acting on
`scaledDFT N (P x)`, merged by `mergeBranch1D N`. -/
theorem mulVec_blockToeplitz_split_eq {N : ℕ} [NeZero N] {α β : Type*} [Fintype β]
    {T : Matrix (Fin N × α) (Fin N × β) ℂ} (hT : Matrix.IsBlockToeplitz T)
    (x : Fin N × β → ℂ) (i : Fin N) (a : α) :
    (T *ᵥ x) (i, a) =
      mergeBranch1D N
        (scaledIDFT N fun k ↦
          (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (evenIdx k) *ᵥ fun b ↦
            scaledDFT N (fun j ↦ x (j, b)) k) a)
        (scaledIDFT N fun k ↦
          (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (oddIdx k) *ᵥ fun b ↦
            scaledDFT N (fun j ↦ (phaseShiftDiag N *ᵥ fun q ↦ x (q, b)) j) k) a)
        i := by
  have hzeroPad : ∀ b : β,
      (fun q ↦ Matrix.zeroPadBlock x (q, b)) = zeroPad1D (fun j ↦ x (j, b)) := by
    intro b
    ext q
    simp [Matrix.zeroPadBlock_def, zeroPad1D_def]
  have heven : ∀ k : Fin N,
      (fun b ↦ scaledDFT (2 * N) (fun q ↦ Matrix.zeroPadBlock x (q, b)) (evenIdx k)) =
        (1 / 2 : ℂ) • fun b ↦ scaledDFT N (fun j ↦ x (j, b)) k := by
    intro k
    ext b
    rw [hzeroPad b, scaledDFT_zeroPad1D_even]
    rfl
  have hodd : ∀ k : Fin N,
      (fun b ↦ scaledDFT (2 * N) (fun q ↦ Matrix.zeroPadBlock x (q, b)) (oddIdx k)) =
        (1 / 2 : ℂ) • fun b ↦
          scaledDFT N (fun j ↦ (phaseShiftDiag N *ᵥ fun q ↦ x (q, b)) j) k := by
    intro k
    ext b
    rw [hzeroPad b, scaledDFT_zeroPad1D_odd]
    rfl
  have hinter :
      (fun m : Fin (2 * N) ↦
        (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) m *ᵥ fun b ↦
          scaledDFT (2 * N) (fun q ↦ Matrix.zeroPadBlock x (q, b)) m) a) =
      interleave1D
        (fun k ↦ (1 / 2 : ℂ) *
          (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (evenIdx k) *ᵥ fun b ↦
            scaledDFT N (fun j ↦ x (j, b)) k) a)
        (fun k ↦ (1 / 2 : ℂ) *
          (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (oddIdx k) *ᵥ fun b ↦
            scaledDFT N (fun j ↦ (phaseShiftDiag N *ᵥ fun q ↦ x (q, b)) j) k) a) := by
    ext m
    by_cases hm : Even (m : ℕ)
    · rcases hm with ⟨l, hl⟩
      have hl_lt : l < N := by omega
      have hm_eq : m = evenIdx ⟨l, hl_lt⟩ := Fin.ext (by rw [evenIdx_val]; dsimp; omega)
      rw [hm_eq, interleave1D_evenIdx, heven ⟨l, hl_lt⟩, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul]
    · rw [Nat.not_even_iff_odd] at hm
      rcases hm with ⟨l, hl⟩
      have hl_lt : l < N := by omega
      have hm_eq : m = oddIdx ⟨l, hl_lt⟩ := Fin.ext (by rw [oddIdx_val]; dsimp; omega)
      rw [hm_eq, interleave1D_oddIdx, hodd ⟨l, hl_lt⟩, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul]
  rw [mulVec_blockToeplitz_eq_scaledDFT hT x i a, hinter]
  have hproj := congrFun (projFirstHalf_scaledIDFT_interleave N
    (fun k ↦ (1 / 2 : ℂ) *
      (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (evenIdx k) *ᵥ fun b ↦
        scaledDFT N (fun j ↦ x (j, b)) k) a)
    (fun k ↦ (1 / 2 : ℂ) *
      (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (oddIdx k) *ᵥ fun b ↦
        scaledDFT N (fun j ↦ (phaseShiftDiag N *ᵥ fun q ↦ x (q, b)) j) k) a)) i
  rw [projFirstHalf_apply] at hproj
  rw [hproj]
  have hidft_smul : ∀ u : Fin N → ℂ,
      scaledIDFT N (fun k ↦ (1 / 2 : ℂ) * u k) = (1 / 2 : ℂ) • scaledIDFT N u := by
    intro u
    ext j
    simp [scaledIDFT_def, Finset.mul_sum, mul_assoc]
  simp only [hidft_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, invPhaseShiftDiag_mulVec_apply,
    mergeBranch1D_apply]
  ring

/-! ### 3. Multilevel Toeplitz frequency data `splitToeplitzFreq` (`T[bId]`) -/

/-- Multilevel frequency array `T_full` obtained by recursively taking the `blockCirculantNegFreq`
DFT along each level `n :: rest` of the `2 * n` block-circulant embedding. -/
noncomputable def toeplitzFullFreq :
    (dims : List ℕ) → Matrix (TensorIdx dims) (TensorIdx dims) ℂ →
      TensorIdx (dims.map (2 * ·)) → ℂ
  | [], T, () => T () ()
  | _ :: dims, T, (k, r) =>
      toeplitzFullFreq dims
        (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) k) r

theorem toeplitzFullFreq_nil (T : Matrix (TensorIdx []) (TensorIdx []) ℂ) :
    toeplitzFullFreq [] T () = T () () := by
  rw [toeplitzFullFreq]

theorem toeplitzFullFreq_cons {n : ℕ} {dims : List ℕ}
    (T : Matrix (TensorIdx (n :: dims)) (TensorIdx (n :: dims)) ℂ)
    (k : Fin (2 * n)) (r : TensorIdx (dims.map (2 * ·))) :
    toeplitzFullFreq (n :: dims) T (k, r) =
      toeplitzFullFreq dims (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) k) r := by
  rw [toeplitzFullFreq]

/-- Embed a parity-indexed frequency coordinate `(bId, x)` (`bId < 2 ^ dims.length`,
`x : TensorIdx dims`) into the full `2n₁ × ... × 2n_d` frequency grid,
placing `evenIdx` (`2 * k`) when the leading bit is `0` and `oddIdx` (`2 * k + 1`) when `1`. -/
def embedFreqIdx :
    (dims : List ℕ) → Fin (2 ^ dims.length) → TensorIdx dims → TensorIdx (dims.map (2 * ·))
  | [], _, () => ()
  | n :: dims, bId, (k, r) =>
      let b0 := bId.1 / 2 ^ dims.length
      let bRem : Fin (2 ^ dims.length) := ⟨bId.1 % 2 ^ dims.length, Nat.mod_lt _ (by positivity)⟩
      let kFull : Fin (2 * n) :=
        if b0 = 0 then evenIdx k else oddIdx k
      (kFull, embedFreqIdx dims bRem r)

theorem embedFreqIdx_nil (bId : Fin (2 ^ ([] : List ℕ).length)) :
    embedFreqIdx [] bId () = () := by
  rw [embedFreqIdx]

theorem embedFreqIdx_cons {n : ℕ} {dims : List ℕ}
    (bId : Fin (2 ^ (n :: dims).length)) (k : Fin n) (r : TensorIdx dims) :
    embedFreqIdx (n :: dims) bId (k, r) =
      (if bId.1 / 2 ^ dims.length = 0 then evenIdx k else oddIdx k,
        embedFreqIdx dims ⟨bId.1 % 2 ^ dims.length, Nat.mod_lt _ (by positivity)⟩ r) := by
  rw [embedFreqIdx]

/-- Split `toeplitzFullFreq dims T` into the `2 ^ d` branch arrays `T[bId] : TensorIdx dims → ℂ`
consumed by `mulBrn` in Algorithm 1. -/
noncomputable def splitToeplitzFreq (dims : List ℕ)
    (T : Matrix (TensorIdx dims) (TensorIdx dims) ℂ) (bId : Fin (2 ^ dims.length)) :
    TensorIdx dims → ℂ :=
  fun x ↦ toeplitzFullFreq dims T (embedFreqIdx dims bId x)

theorem splitToeplitzFreq_nil (T : Matrix (TensorIdx []) (TensorIdx []) ℂ)
    (bId : Fin (2 ^ ([] : List ℕ).length)) :
    splitToeplitzFreq [] T bId () = T () () := by
  unfold splitToeplitzFreq
  rw [embedFreqIdx_nil, toeplitzFullFreq_nil]

theorem splitToeplitzFreq_cons_left {n : ℕ} {dims : List ℕ}
    (T : Matrix (TensorIdx (n :: dims)) (TensorIdx (n :: dims)) ℂ)
    (b : Fin (2 ^ dims.length)) (k : Fin n) (r : TensorIdx dims) :
    splitToeplitzFreq (n :: dims) T ⟨b.1, lt_of_lt_of_le b.2 (by simp [pow_succ])⟩ (k, r) =
      splitToeplitzFreq dims
        (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (evenIdx k)) b r := by
  unfold splitToeplitzFreq
  rw [embedFreqIdx_cons, toeplitzFullFreq_cons]
  have hdiv : b.1 / 2 ^ dims.length = 0 := Nat.div_eq_of_lt b.2
  have hmod : (⟨b.1 % 2 ^ dims.length, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ dims.length)) =
      b := Fin.ext (Nat.mod_eq_of_lt b.2)
  dsimp only
  simp [hdiv, hmod]

theorem splitToeplitzFreq_cons_right {n : ℕ} {dims : List ℕ}
    (T : Matrix (TensorIdx (n :: dims)) (TensorIdx (n :: dims)) ℂ)
    (b : Fin (2 ^ dims.length)) (k : Fin n) (r : TensorIdx dims) :
    splitToeplitzFreq (n :: dims) T
        ⟨2 ^ dims.length + b.1, by simp [pow_succ]; omega⟩ (k, r) =
      splitToeplitzFreq dims
        (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (oddIdx k)) b r := by
  unfold splitToeplitzFreq
  rw [embedFreqIdx_cons, toeplitzFullFreq_cons]
  have hpos : 0 < 2 ^ dims.length := by positivity
  have hdiv : (2 ^ dims.length + b.1) / 2 ^ dims.length = 1 := by
    rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt b.2, zero_add]
  have hmod :
      (⟨(2 ^ dims.length + b.1) % 2 ^ dims.length, Nat.mod_lt _ hpos⟩ :
        Fin (2 ^ dims.length)) = b := by
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt b.2]
  dsimp only
  simp [hdiv, Nat.mod_eq_of_lt b.2]

end Papers.arxiv_2406_17981
