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

public import Papers.arxiv_2406_17981.MultiBlockToeplitz
import Mathlib.Tactic.Ring

/-!
# Split-FFT Block Toeplitz Matrix-Vector Multiplication Algorithm (Algorithm 1)

Recursive split-FFT block Toeplitz multiplication `toeMulBrn` / `toeMul` (`alg:cap`), its
branch primitives `fftAlongHead`, `ifftAlongHead`, `sptBrn`, `mrgBrn`, `mulBrn`, `nxtId`,
and the main correctness theorem `toeMul_eq_mulVec` proving `toeMul dims T v = T *ᵥ v` for
every multilevel block Toeplitz matrix `T` with `∀ n ∈ dims, 1 ≤ n`.

## Main declarations

- `Papers.arxiv_2406_17981.fftAlongHead` and `ifftAlongHead`: forward `scaledDFT` and inverse
  `scaledIDFT` applied along the leading tensor dimension `n` of `TensorIdx (n :: dims)`.
- `Papers.arxiv_2406_17981.sptBrn`, `mrgBrn`, `mulBrn`, and `nxtId`: the four branch
  subroutines of Algorithm 1.
- `Papers.arxiv_2406_17981.toeMulBrn` and `toeMul`: recursive branching multiplication
  `toeMulBrn dims T bId v` and top-level `toeMul dims T v = toeMulBrn dims T 0 v`.
- `Papers.arxiv_2406_17981.toeMul_eq_mulVec`: main correctness theorem proving
  `toeMul dims T v = T *ᵥ v` for any multilevel block Toeplitz matrix `T` with positive
  dimensions `∀ n ∈ dims, 1 ≤ n`.
- `Papers.arxiv_2406_17981.toeMul_2x2_block_witness`: explicit concrete 2-level (`2 × 2`
  blocks of `2 × 2` blocks, total `4 × 4` non-symmetric matrix) verification confirming
  `toeMul [2, 2] T v = T *ᵥ v` on a genuine multilevel block Toeplitz instance.

## Source correspondence

- `toeMul.tex` (`arXiv:2406.17981v1`, Section II.B, Algorithm 1
  `\label{alg:cap}` lines 212–243, Figure `\label{fig:treebranch}` lines 118–132):
  - `FFT_d` / `iFFT_d` (lines 219, 233): `fftAlongHead`, `ifftAlongHead`.
  - `sptBrn` (line 223): `sptBrn`.
  - `nxtId` (line 226): `nxtId`.
  - `mrgBrn` (line 228): `mrgBrn`.
  - `mulBrn` (line 230): `mulBrn`.
  - `toeMulBrn` / `toeMul` (lines 212–235): `toeMulBrn`, `toeMul`.
  - Ensure `y = Tv` (line 215): `toeMul_eq_mulVec`.

## Formalization Notes

- None in this module (in Algorithm 1 line 223, `sptBrn` is applied before `toeMulBrn` so the
  odd branch carries `FFT_d(P_d v)` into level `d + 1`; this matches Section II.A lines
  140–196).
-/

public section

open scoped BigOperators Matrix
open Complex

namespace Papers.arxiv_2406_17981

/-! ### 1. Algorithm 1 primitives (`fftAlongHead`, `ifftAlongHead`, `sptBrn`, `mrgBrn`, `mulBrn`) -/

/-- Forward `scaledDFT n` applied along the leading mode of a tensor
`v : TensorIdx (n :: dims) → ℂ`. -/
noncomputable def fftAlongHead {n : ℕ} {dims : List ℕ}
    (v : TensorIdx (n :: dims) → ℂ) : TensorIdx (n :: dims) → ℂ :=
  fun (k, r) ↦ scaledDFT n (fun j ↦ v (j, r)) k

theorem fftAlongHead_apply {n : ℕ} {dims : List ℕ}
    (v : TensorIdx (n :: dims) → ℂ) (k : Fin n) (r : TensorIdx dims) :
    fftAlongHead v (k, r) = scaledDFT n (fun j ↦ v (j, r)) k := by
  unfold fftAlongHead; rfl

/-- Inverse `scaledIDFT n` applied along the leading mode of a tensor
`w : TensorIdx (n :: dims) → ℂ`. -/
noncomputable def ifftAlongHead {n : ℕ} {dims : List ℕ}
    (w : TensorIdx (n :: dims) → ℂ) : TensorIdx (n :: dims) → ℂ :=
  fun (i, r) ↦ scaledIDFT n (fun k ↦ w (k, r)) i

theorem ifftAlongHead_apply {n : ℕ} {dims : List ℕ}
    (w : TensorIdx (n :: dims) → ℂ) (i : Fin n) (r : TensorIdx dims) :
    ifftAlongHead w (i, r) = scaledIDFT n (fun k ↦ w (k, r)) i := by
  unfold ifftAlongHead; rfl

/-- Splitting operation `sptBrn`: given a physical-space slice `v : TensorIdx (n :: dims) → ℂ`,
forms its phase-shifted child copy `P_n v` along the leading mode. Note that in Algorithm 1 the
parent holds `v` and produces `(v_even_in = fftAlongHead v, v_odd_in = fftAlongHead (P_n v))`
before recursing on level `d + 1`. -/
noncomputable def sptBrn {n : ℕ} {dims : List ℕ}
    (v : TensorIdx (n :: dims) → ℂ) : TensorIdx (n :: dims) → ℂ :=
  fun (k, r) ↦ phaseShiftEntry n k * v (k, r)

theorem sptBrn_apply {n : ℕ} {dims : List ℕ}
    (v : TensorIdx (n :: dims) → ℂ) (k : Fin n) (r : TensorIdx dims) :
    sptBrn v (k, r) = phaseShiftEntry n k * v (k, r) := by
  unfold sptBrn; rfl

/-- Branch merge operation `mrgBrn`: combines the even and odd inverse-FFT child outputs along
the leading mode via `mergeBranch1D n` (`(1 / 2) * (v_even + Pᴴ v_odd)`). -/
noncomputable def mrgBrn {n : ℕ} {dims : List ℕ}
    (vEven vOdd : TensorIdx (n :: dims) → ℂ) : TensorIdx (n :: dims) → ℂ :=
  fun (i, r) ↦ mergeBranch1D n (fun j ↦ vEven (j, r)) (fun j ↦ vOdd (j, r)) i

theorem mrgBrn_apply {n : ℕ} {dims : List ℕ}
    (vEven vOdd : TensorIdx (n :: dims) → ℂ) (i : Fin n) (r : TensorIdx dims) :
    mrgBrn vEven vOdd (i, r) =
      mergeBranch1D n (fun j ↦ vEven (j, r)) (fun j ↦ vOdd (j, r)) i := by
  unfold mrgBrn; rfl

/-- Leaf diagonal multiplication `mulBrn` multiplying a branch vector by `T[bId]`. -/
def mulBrn {dims : List ℕ} (v tSlice : TensorIdx dims → ℂ) : TensorIdx dims → ℂ :=
  fun x ↦ tSlice x * v x

theorem mulBrn_apply {dims : List ℕ} (v tSlice : TensorIdx dims → ℂ) (x : TensorIdx dims) :
    mulBrn v tSlice x = tSlice x * v x := by
  unfold mulBrn; rfl

/-- Next branch identifier `nxtId` assigning the odd child index `bId + 2 ^ rem.length`
(offset in the binary parity tree at remaining depth `rem.length`). -/
def nxtId (rem : List ℕ) (bId : ℕ) : ℕ :=
  bId + 2 ^ rem.length

/-- Helper shifting branch indices along a binary subtree rooted at `bId`. Note that the
global parity tree over `fullDims` splits along the outer level first, so a branch at
remaining list `rem` indexed by relative `bId` corresponds to `(fun b ↦ ...)` at offset `bId`.
For Algorithm 1 (`toeMulBrn`), we pass the full Toeplitz frequency table `T_slices` of the
sub-problem along with the branch offset `bId : ℕ` incremented by
`nxtId rem bId = bId + 2 ^ rem.length` on the odd branch, matching Algorithm 1 lines 225–226. -/
theorem nxtId_def (rem : List ℕ) (bId : ℕ) : nxtId rem bId = bId + 2 ^ rem.length := by
  unfold nxtId; rfl

/-! ### 2. Recursive Algorithm 1 (`toeMulBrn` and `toeMul`) -/

/-- Recursive branch execution `toeMulBrn` of Algorithm 1 (`alg:cap`):
- At the leaf depth (`dims = []`), multiplies `v` pointwise with `tSlices` at `bId` (`mulBrn`).
- At level `n :: rem`, splits `v` along the leading mode into `vEvenIn = fftAlongHead v` and
  `vOddIn = fftAlongHead (sptBrn v)`, recurses on both progeny branches over `rem` passing `bId`
  (for even indices) and `nxtId rem bId` (for odd indices), applies `ifftAlongHead` to each
  returned frequency slice, and merges via `mrgBrn`. -/
noncomputable def toeMulBrn :
    (dims : List ℕ) → (ℕ → TensorIdx dims → ℂ) → ℕ →
      (TensorIdx dims → ℂ) → (TensorIdx dims → ℂ)
  | [], tSlices, bId, v => mulBrn v (tSlices bId)
  | n :: rem, tSlices, bId, v =>
      let vEvenIn := fftAlongHead v
      let vOddIn := fftAlongHead (sptBrn v)
      let yEvenFreq : TensorIdx (n :: rem) → ℂ :=
        fun (k, r) ↦
          toeMulBrn rem (fun b r' ↦ tSlices b (k, r')) bId (fun r' ↦ vEvenIn (k, r')) r
      let yOddFreq : TensorIdx (n :: rem) → ℂ :=
        fun (k, r) ↦
          toeMulBrn rem (fun b r' ↦ tSlices b (k, r')) (nxtId rem bId)
            (fun r' ↦ vOddIn (k, r')) r
      mrgBrn (ifftAlongHead yEvenFreq) (ifftAlongHead yOddFreq)

/-- Zero-extended `ℕ → TensorIdx dims → ℂ` accessor for `splitToeplitzFreq dims T`, returning
`splitToeplitzFreq dims T ⟨bId, h⟩` when `bId < 2 ^ dims.length` and `0` otherwise. -/
noncomputable def toeplitzSliceAt (dims : List ℕ)
    (T : Matrix (TensorIdx dims) (TensorIdx dims) ℂ) (bId : ℕ) :
    TensorIdx dims → ℂ :=
  if h : bId < 2 ^ dims.length then splitToeplitzFreq dims T ⟨bId, h⟩ else 0

theorem toeplitzSliceAt_lt {dims : List ℕ}
    (T : Matrix (TensorIdx dims) (TensorIdx dims) ℂ) {bId : ℕ} (h : bId < 2 ^ dims.length) :
    toeplitzSliceAt dims T bId = splitToeplitzFreq dims T ⟨bId, h⟩ := by
  unfold toeplitzSliceAt
  simp only [h, ↓reduceDIte]

/-- Congruence principle for `toeMulBrn`: if two `tSlices` agree on all indices
`[bId, bId + 2 ^ dims.length)`, then `toeMulBrn dims` produces the exact same output. -/
theorem toeMulBrn_congr :
    ∀ (dims : List ℕ) (t₁ t₂ : ℕ → TensorIdx dims → ℂ) (bId : ℕ) (v : TensorIdx dims → ℂ),
      (∀ d < 2 ^ dims.length, t₁ (bId + d) = t₂ (bId + d)) →
        toeMulBrn dims t₁ bId v = toeMulBrn dims t₂ bId v
  | [], t₁, t₂, bId, v, h => by
    unfold toeMulBrn mulBrn
    have h0 := h 0 (by simp)
    simp only [add_zero] at h0
    rw [h0]
  | n :: rem, t₁, t₂, bId, v, h => by
    unfold toeMulBrn
    dsimp only
    congr 1
    · congr 1
      ext ⟨k, r⟩
      dsimp only
      have ih := toeMulBrn_congr rem (fun b r' ↦ t₁ b (k, r')) (fun b r' ↦ t₂ b (k, r')) bId
        (fun r' ↦ fftAlongHead v (k, r')) fun d hd ↦ by
        ext r'
        have h' := h d (lt_of_lt_of_le hd (by simp [pow_succ]))
        exact congrFun h' (k, r')
      exact congrFun ih r
    · congr 1
      ext ⟨k, r⟩
      dsimp only
      have ih := toeMulBrn_congr rem (fun b r' ↦ t₁ b (k, r')) (fun b r' ↦ t₂ b (k, r'))
        (nxtId rem bId) (fun r' ↦ fftAlongHead (sptBrn v) (k, r')) fun d hd ↦ by
        ext r'
        rw [nxtId_def, add_assoc]
        have h' := h (2 ^ rem.length + d) (by simp [pow_succ]; omega)
        exact congrFun h' (k, r')
      exact congrFun ih r

/-- Shifting `bId` in `toeMulBrn` by an offset `offset : ℕ` is equivalent to shifting the input
table `tSlices` by `offset`. -/
theorem toeMulBrn_add_shift :
    ∀ (dims : List ℕ) (tSlices : ℕ → TensorIdx dims → ℂ) (offset bId : ℕ)
      (v : TensorIdx dims → ℂ),
      toeMulBrn dims tSlices (offset + bId) v =
        toeMulBrn dims (fun b ↦ tSlices (offset + b)) bId v
  | [], _, _, _, _ => by
    unfold toeMulBrn
    rfl
  | n :: rem, tSlices, offset, bId, v => by
    unfold toeMulBrn
    dsimp only
    congr 1
    · congr 1
      ext ⟨k, r⟩
      dsimp only
      exact congrFun
        (toeMulBrn_add_shift rem (fun b r' ↦ tSlices b (k, r')) offset bId
          (fun r' ↦ fftAlongHead v (k, r'))) r
    · congr 1
      ext ⟨k, r⟩
      dsimp only
      have hnxt : nxtId rem (offset + bId) = offset + nxtId rem bId := by
        simp only [nxtId_def]; ring
      rw [hnxt]
      exact congrFun
        (toeMulBrn_add_shift rem (fun b r' ↦ tSlices b (k, r')) offset (nxtId rem bId)
          (fun r' ↦ fftAlongHead (sptBrn v) (k, r'))) r

/-- Top-level split-FFT block Toeplitz matrix-vector product `toeMul dims T v` launching
`toeMulBrn` at `bId = 0` on `toeplitzSliceAt dims T`. -/
noncomputable def toeMul (dims : List ℕ)
    (T : Matrix (TensorIdx dims) (TensorIdx dims) ℂ)
    (v : TensorIdx dims → ℂ) : TensorIdx dims → ℂ :=
  toeMulBrn dims (toeplitzSliceAt dims T) 0 v

theorem toeMul_nil (T : Matrix (TensorIdx []) (TensorIdx []) ℂ) (v : TensorIdx [] → ℂ) :
    toeMul [] T v () = T () () * v () := by
  unfold toeMul toeMulBrn mulBrn
  rw [toeplitzSliceAt_lt T (by simp), splitToeplitzFreq_nil]

theorem toeMul_cons {n : ℕ} {rem : List ℕ}
    (T : Matrix (TensorIdx (n :: rem)) (TensorIdx (n :: rem)) ℂ)
    (v : TensorIdx (n :: rem) → ℂ) (i : Fin n) (r : TensorIdx rem) :
    toeMul (n :: rem) T v (i, r) =
      mergeBranch1D n
        (scaledIDFT n fun k ↦
          toeMul rem (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (evenIdx k))
            (fun r' ↦ scaledDFT n (fun j ↦ v (j, r')) k) r)
        (scaledIDFT n fun k ↦
          toeMul rem (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (oddIdx k))
            (fun r' ↦ scaledDFT n (fun j ↦ phaseShiftEntry n j * v (j, r')) k) r)
        i := by
  unfold toeMul
  rw [toeMulBrn]
  have heven_slice : ∀ k : Fin n,
      toeMulBrn rem (fun b r' ↦ toeplitzSliceAt (n :: rem) T b (k, r')) 0
        (fun r' ↦ fftAlongHead v (k, r')) =
      toeMulBrn rem
        (toeplitzSliceAt rem
          (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (evenIdx k)))
        0 (fun r' ↦ scaledDFT n (fun j ↦ v (j, r')) k) := by
    intro k
    have hfun :
        (fun r' ↦ fftAlongHead v (k, r')) = fun r' ↦ scaledDFT n (fun j ↦ v (j, r')) k := by
      ext r'; exact fftAlongHead_apply v k r'
    rw [hfun]
    refine toeMulBrn_congr rem _ _ 0 _ fun d hd ↦ ?_
    rw [zero_add]
    ext r'
    have hd' : d < 2 ^ (n :: rem).length := lt_of_lt_of_le hd (by simp [pow_succ])
    rw [toeplitzSliceAt_lt T hd', toeplitzSliceAt_lt _ hd]
    exact splitToeplitzFreq_cons_left T ⟨d, hd⟩ k r'
  have hodd_slice : ∀ k : Fin n,
      toeMulBrn rem (fun b r' ↦ toeplitzSliceAt (n :: rem) T b (k, r')) (nxtId rem 0)
        (fun r' ↦ fftAlongHead (sptBrn v) (k, r')) =
      toeMulBrn rem
        (toeplitzSliceAt rem (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (oddIdx k)))
        0 (fun r' ↦ scaledDFT n (fun j ↦ phaseShiftEntry n j * v (j, r')) k) := by
    intro k
    have hfun : (fun r' ↦ fftAlongHead (sptBrn v) (k, r')) =
        fun r' ↦ scaledDFT n (fun j ↦ phaseShiftEntry n j * v (j, r')) k := by
      ext r'
      rw [fftAlongHead_apply]
      exact congrArg (fun f ↦ scaledDFT n f k) (funext fun j ↦ sptBrn_apply v j r')
    rw [hfun]
    have hnxt0 : nxtId rem 0 = 2 ^ rem.length + 0 := by simp [nxtId_def]
    rw [hnxt0, toeMulBrn_add_shift rem (fun b r' ↦ toeplitzSliceAt (n :: rem) T b (k, r'))
      (2 ^ rem.length) 0]
    refine toeMulBrn_congr rem _ _ 0 _ fun d hd ↦ ?_
    rw [zero_add]
    ext r'
    have hd' : 2 ^ rem.length + d < 2 ^ (n :: rem).length := by simp [pow_succ]; omega
    rw [toeplitzSliceAt_lt T hd', toeplitzSliceAt_lt _ hd]
    exact splitToeplitzFreq_cons_right T ⟨d, hd⟩ k r'
  simp only [mrgBrn_apply, ifftAlongHead_apply]
  refine congrArg₂ (fun u₁ u₂ ↦ mergeBranch1D n u₁ u₂ i) ?_ ?_
  · refine congrArg (scaledIDFT n) ?_
    ext k
    exact congrFun (heven_slice k) r
  · refine congrArg (scaledIDFT n) ?_
    ext k
    exact congrFun (hodd_slice k) r

/-! ### 3. Main correctness theorem: `toeMul dims T v = T *ᵥ v` -/

/-- **Main Correctness Theorem (Algorithm 1, `Ensure y = Tv`)**: for any number of Toeplitz
levels `dims : List ℕ` with positive side lengths `∀ n ∈ dims, 1 ≤ n`, and any multilevel block
Toeplitz matrix `T : Matrix (TensorIdx dims) (TensorIdx dims) ℂ` (`IsMultiBlockToeplitz dims T`),
the split-FFT algorithm `toeMul dims T v` equals the exact matrix-vector product `T *ᵥ v`. -/
theorem toeMul_eq_mulVec :
    ∀ (dims : List ℕ) (_hdims : ∀ n ∈ dims, 1 ≤ n)
      (T : Matrix (TensorIdx dims) (TensorIdx dims) ℂ),
      IsMultiBlockToeplitz dims T →
      ∀ (v : TensorIdx dims → ℂ), toeMul dims T v = T *ᵥ v
  | [], _, T, _, v => by
    ext ⟨⟩
    rw [toeMul_nil]
    let T' : Matrix Unit Unit ℂ := T
    have hmv : (T *ᵥ v) () = ∑ j : Unit, T' () j * v j := rfl
    rw [hmv, Fintype.sum_unique]
  | n :: rem, hdims, T, hT, v => by
    have hn : 1 ≤ n := hdims n (by simp)
    have hrem : ∀ m ∈ rem, 1 ≤ m := fun m hm ↦ hdims m (by simp [hm])
    have : NeZero n := ⟨by omega⟩
    have ih := fun (k : Fin (2 * n)) ↦
      toeMul_eq_mulVec rem hrem
        (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) k)
        (isMultiBlockToeplitz_blockCirculantNegFreq_embed hT k)
    rw [isMultiBlockToeplitz_cons] at hT
    ext ⟨i, r⟩
    rw [toeMul_cons]
    have heven_ih : ∀ k : Fin n,
        toeMul rem (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (evenIdx k))
          (fun r' ↦ scaledDFT n (fun j ↦ v (j, r')) k) r =
        (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (evenIdx k) *ᵥ
          fun r' ↦ scaledDFT n (fun j ↦ v (j, r')) k) r := by
      intro k
      exact congrFun (ih (evenIdx k) _) r
    have hodd_ih : ∀ k : Fin n,
        toeMul rem (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (oddIdx k))
          (fun r' ↦ scaledDFT n (fun j ↦ phaseShiftEntry n j * v (j, r')) k) r =
        (blockCirculantNegFreq (Matrix.blockToeplitzEmbedBlocks T) (oddIdx k) *ᵥ
          fun r' ↦ scaledDFT n (fun j ↦ (phaseShiftDiag n *ᵥ fun q ↦ v (q, r')) j) k) r := by
      intro k
      have hphase : (fun r' ↦ scaledDFT n (fun j ↦ phaseShiftEntry n j * v (j, r')) k) =
          (fun r' ↦ scaledDFT n (fun j ↦ (phaseShiftDiag n *ᵥ fun q ↦ v (q, r')) j) k) := by
        ext r'
        simp only [phaseShiftDiag_mulVec_apply]
      rw [hphase]
      exact congrFun (ih (oddIdx k) _) r
    simp_rw [heven_ih, hodd_ih]
    exact (mulVec_blockToeplitz_split_eq hT.1 v i r).symm

/-! ### 4. Concrete 2-level (`2 × 2` blocks of `2 × 2`) verification -/

/-- Explicit non-symmetric 2-level block Toeplitz matrix `T` on `TensorIdx [2, 2]` and witness
verifying `IsMultiBlockToeplitz [2, 2] T` and `toeMul [2, 2] T v = T *ᵥ v`. -/
theorem toeMul_2x2_block_witness :
    let B0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 3, 1]
    let B1 : Matrix (Fin 2) (Fin 2) ℂ := !![4, 5; 6, 4]
    let Bneg1 : Matrix (Fin 2) (Fin 2) ℂ := !![7, 8; 9, 7]
    let T : Matrix (TensorIdx [2, 2]) (TensorIdx [2, 2]) ℂ :=
      Matrix.of fun (i₁, (i₂, _)) (j₁, (j₂, _)) ↦
        let b : Matrix (Fin 2) (Fin 2) ℂ :=
          if i₁ = j₁ then B0 else if (j₁ : ℕ) < i₁ then B1 else Bneg1
        b i₂ j₂
    let v : TensorIdx [2, 2] → ℂ := fun (i₁, (i₂, _)) ↦
      ((i₁ : ℂ) + 2 * (i₂ : ℂ) + 1)
    IsMultiBlockToeplitz [2, 2] T ∧ toeMul [2, 2] T v = T *ᵥ v := by
  intro B0 B1 Bneg1 T v
  have hT : IsMultiBlockToeplitz [2, 2] T := by
    rw [isMultiBlockToeplitz_cons]
    refine ⟨?_, fun i j ↦ ?_⟩
    · intro i₁ j₁ i₂ j₂ a b heq
      rcases i₁ with ⟨i₁, hi₁⟩; rcases j₁ with ⟨j₁, hj₁⟩
      rcases i₂ with ⟨i₂, hi₂⟩; rcases j₂ with ⟨j₂, hj₂⟩
      rcases a with ⟨a, ⟨⟩⟩; rcases b with ⟨b, ⟨⟩⟩
      dsimp only at heq
      have hc₁ : (i₁ = 0 ∧ j₁ = 0) ∨ (i₁ = 0 ∧ j₁ = 1) ∨
          (i₁ = 1 ∧ j₁ = 0) ∨ (i₁ = 1 ∧ j₁ = 1) := by omega
      have hc₂ : (i₂ = 0 ∧ j₂ = 0) ∨ (i₂ = 0 ∧ j₂ = 1) ∨
          (i₂ = 1 ∧ j₂ = 0) ∨ (i₂ = 1 ∧ j₂ = 1) := by omega
      rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hc₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (try omega) <;> rfl
    · rw [isMultiBlockToeplitz_cons]
      refine ⟨?_, fun _ _ ↦ by rw [isMultiBlockToeplitz_nil]; trivial⟩
      intro i₁ j₁ i₂ j₂ ⟨⟩ ⟨⟩ heq
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      rcases i₁ with ⟨i₁, hi₁⟩; rcases j₁ with ⟨j₁, hj₁⟩
      rcases i₂ with ⟨i₂, hi₂⟩; rcases j₂ with ⟨j₂, hj₂⟩
      dsimp only at heq
      have h0 : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨
          (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) := by omega
      have hc : (i₁ = 0 ∧ j₁ = 0) ∨ (i₁ = 0 ∧ j₁ = 1) ∨
          (i₁ = 1 ∧ j₁ = 0) ∨ (i₁ = 1 ∧ j₁ = 1) := by omega
      have hd : (i₂ = 0 ∧ j₂ = 0) ∨ (i₂ = 0 ∧ j₂ = 1) ∨
          (i₂ = 1 ∧ j₂ = 0) ∨ (i₂ = 1 ∧ j₂ = 1) := by omega
      rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (try omega) <;> rfl
  exact ⟨hT, toeMul_eq_mulVec [2, 2]
    (fun _ hm ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> omega)
    T hT v⟩

end Papers.arxiv_2406_17981
