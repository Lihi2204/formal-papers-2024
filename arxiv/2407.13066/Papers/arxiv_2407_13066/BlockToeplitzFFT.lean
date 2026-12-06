module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeram Venkat, Milinda Fernando, Stefan
   Henneking, Omar Ghattas, "Fast and Scalable FFT-Based GPU-Accelerated Algorithms for
   Block-Triangular Toeplitz Matrices with Application to Linear Inverse Problems Governed by
   Autonomous Dynamical Systems", arXiv:2407.13066, https://arxiv.org/abs/2407.13066, DOI:
   https://doi.org/10.1137/24m1683172. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CirculantToeplitz
public import PaperLib.LinearAlgebra.Matrix.BlockSwap
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.LinearAlgebra.Matrix.BlockTriangularRank

/-!
# Block-Triangular Toeplitz FFT Matrix-Vector Multiplication (`arXiv:2407.13066`)

Formalization of the FFT-based forward and adjoint matrix-vector multiplication algorithms for
generic block lower-triangular Toeplitz operators (parameter-to-observable maps of linear
time-invariant systems) in Sreeram Venkat, Milinda Fernando, Stefan Henneking, and Omar Ghattas,
*Fast And Scalable FFT-Based GPU-Accelerated Algorithms for Block-Triangular Toeplitz Matrices
With Application to Linear Inverse Problems Governed by Autonomous Dynamical Systems*
(`{background,methods,appendix}.tex`, Sections 2.4, 3.1, 3.3–3.5,
and Appendix A; distributed 2D processor-grid partitioning lives in
`Papers.arxiv_2407_13066.ProcessorGridFFT`).

Rebases the paper's block lower-triangular Toeplitz operator and rectangular frequency-domain
block-diagonal operator directly onto `Matrix.blockLowerToeplitz`, `Matrix.IsBlockToeplitz`,
`Matrix.IsBlockLowerTriangular`, `Matrix.blockToeplitzEmbed`, `Matrix.blockCirculantFreq`, and
`Matrix.blockDiagRect` from `PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT`, and bridges
the paper's negative-phase `unitaryDFT1D` pipeline to `BlockToeplitzDFT`'s positive-phase
`posDFTMatrix` FFT matvecs.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_13066`:
1. **Block lower-triangular Toeplitz structure and TOSI ↔ SOTI invariance**:
   - `isLowerBlockTriangularBy_blockLowerToeplitz`,
     `isUpperBlockTriangularBy_blockLowerToeplitz_transpose`,
     `isUpperBlockTriangularBy_blockLowerToeplitz_conjTranspose`.
   - `sotiKernelBlock`, `sotiKernelBlock_def`, `sotiKernelBlock_apply`,
     `isToeplitz_sotiKernelBlock`, `sotiKernelBlock_map`, `circulantEmbedVec_sotiKernelBlock`,
     `prodSwap_blockLowerToeplitz_block`, `prodSwap_blockLowerToeplitz_mulVec`,
     `prodSwap_blockLowerToeplitz_mulVec_soti`,
     `conjTranspose_prodSwap_blockLowerToeplitz_mulVec_soti`.
2. **Setup, forward matvec, adjoint matvec, and `BlockToeplitzDFT` bridges**:
   - `p2oBlockSpectrum`, `p2oBlockSpectrum_def`, `p2oBlockSpectrum_apply`,
     `p2oBlockSpectrum_eq_zeroPadFin`, `p2oBlockSpectrumReal`, `p2oBlockSpectrumReal_def`,
     `p2oBlockSpectrumReal_apply`, `star_p2oBlockSpectrumReal`.
   - `blockToeplitzEmbedBlocks_blockLowerToeplitz_apply`,
     `p2oBlockSpectrum_eq_blockFourierBlocks`, `p2oBlockSpectrum_eq_blockCirculantFreq`.
   - `p2oFFTForwardVec`, `p2oFFTForwardVec_def`, `p2oFFTForwardVec_apply`,
     `p2oFFTAdjointVec`, `p2oFFTAdjointVec_def`, `p2oFFTAdjointVec_apply`.
   - `p2oFFTForwardVec_eq_mulVec`, `p2oFFTAdjointVec_eq_conjTranspose_mulVec`,
     `p2oFFTForwardVec_soti_eq_mulVec`, `p2oFFTAdjointVec_soti_eq_conjTranspose_mulVec`,
     `ofReal_blockLowerToeplitz_mulVec_eq_p2oFFTForwardVec`,
     `ofReal_transpose_blockLowerToeplitz_mulVec_eq_p2oFFTAdjointVec`,
     `p2oFFTForwardVec_eq_blockToeplitzDFT`, `p2oFFTAdjointVec_eq_blockToeplitzDFT`.
3. **Appendix A elementwise-product reduction equivalence and I/O comparison**:
   - `p2oEWPBlockVec`, `p2oEWPBlockVec_def`, `p2oEWPBlockVec_apply`,
     `p2oEWPBlockVec_eq_diagonal_mulVec`, `p2oEWPReduceForward`, `p2oEWPReduceForward_def`,
     `p2oEWPReduceForward_apply`, `p2oEWPReduceAdjoint`, `p2oEWPReduceAdjoint_def`,
     `p2oEWPReduceAdjoint_apply`, `p2oEWPReduceAdjoint_eq_forward_conjTranspose`.
   - `p2oEWPReduceForward_eq_blockDiagRect_mulVec`,
     `p2oEWPReduceAdjoint_eq_conjTranspose_blockDiagRect_mulVec`,
     `p2oFFTForwardVec_eq_ewpReduce`, `p2oFFTAdjointVec_eq_ewpReduce`.
   - `sbgemv_io_lt_ewp_iff`, `sbgemv_io_lt_ewp_iff_real`, `sbgemv_io_lt_ewp_of_dims`.
4. **Source discrepancy counterexamples and `[Nontrivial]` witnesses**:
   - `toeplitz_inv_sqrt_unitaryDFT1D_ne_mulVec`, `toeplitz_inv_sqrt_posDFTMatrix_ne_mulVec`,
     `toeplitz_conjTranspose_inv_sqrt_unitaryDFT1D_ne_mulVec`, `p2oFFT_fin2_rect_witness`.

## Source correspondence

- `background.tex` (Section 2.4):
  - Eq. (4) (`eq:ToeplitzMatrix`), Eq. (7) (`eq:CirculantMatrix`): `Matrix.toeplitz`,
    `Matrix.circulantEmbed`, `Matrix.IsToeplitz.mulVec_eq_headFin_unitaryDFT1D`
    (from `PaperLib.Analysis.Fourier.CirculantToeplitz`).
  - Eq. (8) (`eq:FFTMatrixVectorProduct`): corrected in `p2oFFTForwardVec_eq_mulVec`; source
    scaling discrepancy witnessed for all `n ≥ 1` by `toeplitz_inv_sqrt_unitaryDFT1D_ne_mulVec`
    and `toeplitz_inv_sqrt_posDFTMatrix_ne_mulVec`.
- `methods.tex` (Sections 3.1, 3.3–3.5):
  - Eq. (9) (`eq:BlockToeplitzMatrix`): `Matrix.blockLowerToeplitz`,
    `Matrix.isBlockToeplitz_blockLowerToeplitz`, `Matrix.isBlockLowerTriangular_blockLowerToeplitz`,
    `isLowerBlockTriangularBy_blockLowerToeplitz`,
    `isUpperBlockTriangularBy_blockLowerToeplitz_transpose`,
    `isUpperBlockTriangularBy_blockLowerToeplitz_conjTranspose`.
  - Section 3.1 (`sec:IndexTransformation`): `sotiKernelBlock`, `isToeplitz_sotiKernelBlock`,
    `prodSwap_blockLowerToeplitz_block`, `prodSwap_blockLowerToeplitz_mulVec`.
  - Algorithm 1 (`alg:setup`): `p2oBlockSpectrum`, `p2oBlockSpectrum_eq_zeroPadFin`,
    `p2oBlockSpectrumReal`, `p2oBlockSpectrum_eq_blockFourierBlocks`,
    `p2oBlockSpectrum_eq_blockCirculantFreq`.
  - Algorithm 2 (`alg:matvec`), Section 3.3 (`sec:LocalMatvec`): `p2oFFTForwardVec`,
    `p2oFFTForwardVec_eq_mulVec`, `p2oFFTForwardVec_soti_eq_mulVec`,
    `ofReal_blockLowerToeplitz_mulVec_eq_p2oFFTForwardVec`,
    `p2oFFTForwardVec_eq_blockToeplitzDFT`.
  - Algorithm 3 (`alg:matvec2`), Section 3.4 (`sec:MatvecWithBlockToeplitzConjugateTranspose`):
    `p2oFFTAdjointVec`, `p2oFFTAdjointVec_eq_conjTranspose_mulVec`,
    `p2oFFTAdjointVec_soti_eq_conjTranspose_mulVec`,
    `ofReal_transpose_blockLowerToeplitz_mulVec_eq_p2oFFTAdjointVec`,
    `p2oFFTAdjointVec_eq_blockToeplitzDFT`.
  - Eq. (25) (`eq:AdjointFFTMatvec`): corrected in `p2oFFTAdjointVec_eq_conjTranspose_mulVec`;
    source scaling discrepancy witnessed for all `n ≥ 1` by
    `toeplitz_conjTranspose_inv_sqrt_unitaryDFT1D_ne_mulVec`.
- `appendix.tex`:
  - EWP + local reduction equivalence: `p2oEWPBlockVec`, `p2oEWPReduceForward`,
    `p2oEWPReduceAdjoint`, `p2oEWPReduceForward_eq_blockDiagRect_mulVec`,
    `p2oEWPReduceAdjoint_eq_conjTranspose_blockDiagRect_mulVec`,
    `p2oFFTForwardVec_eq_ewpReduce`, `p2oFFTAdjointVec_eq_ewpReduce`.
  - Device-memory I/O inequality (`1M + 4V < 3M + 2V` iff `V < M`):
    `sbgemv_io_lt_ewp_iff`, `sbgemv_io_lt_ewp_iff_real`, `sbgemv_io_lt_ewp_of_dims`.

## Formalization Notes

See `README.md#formalization-notes`:
1. **`eq:FFTMatrixVectorProduct` (`background.tex`, lines 305–308)**: The paper writes
   `M_circ = (2n)^{-1/2} D⁻¹ diag((M_circ)_{0:}^) D` and `IFFT((2n)^{-1/2} (M_circ)_{0:}^ ⊙ û)`
   while stating that `D` is unitary (`D⁻¹ = D*` in `methods.tex`, line 192). With unitary DFT
   normalization (`D_{k,j} = (2n)^{-1/2} exp(∓ 2πi kj / (2n))`), the circulant eigenvalues are
   `√(2n) (D (M_circ)_{0:})_k`, not `(2n)^{-1/2} (D (M_circ)_{0:})_k`. For every `n ≥ 1`, taking
   `M_toep = Matrix.of (fun _ _ ↦ 1)` and `x = fun _ ↦ 1`, the `(2n)^{-1/2}` formula yields
   `1/2 ≠ n = (M_toep *ᵥ x) 0` (witnessed by `toeplitz_inv_sqrt_unitaryDFT1D_ne_mulVec` and
   `toeplitz_inv_sqrt_posDFTMatrix_ne_mulVec`).
2. **`eq:AdjointFFTMatvec` (`methods.tex`, lines 192–198)**: Repeats the inverse `(2n)^{-1/2}`
   prefactor in `M_circ* = (2n)^{-1/2} D⁻¹ diag((M_circ)_{0:}^)* D`, yielding `1/2 ≠ n` for every
   `n ≥ 1` (witnessed by `toeplitz_conjTranspose_inv_sqrt_unitaryDFT1D_ne_mulVec`). The exact
   formulas multiply by `√(2n)` (`Matrix.IsToeplitz.mulVec_eq_headFin_unitaryDFT1D`,
   `Matrix.IsToeplitz.conjTranspose_mulVec_eq_headFin_unitaryDFT1D`).
-/

public section

namespace Papers.arxiv_2407_13066

open Matrix PaperLib.Matrix
open scoped BigOperators Matrix Real

/-! ### 1. Block Lower-Triangular Toeplitz Structure and TOSI ↔ SOTI Invariance -/

section BlockLowerToeplitz

/-- `Matrix.blockLowerToeplitz K` is lower block-triangular with respect to the time coordinate
`Prod.fst`. -/
theorem isLowerBlockTriangularBy_blockLowerToeplitz {N_t : ℕ} {α β R : Type*} [Zero R]
    (K : Fin N_t → Matrix α β R) :
    (blockLowerToeplitz K).IsLowerBlockTriangularBy Prod.fst Prod.fst :=
  fun _ _ hpq ↦ isBlockLowerTriangular_blockLowerToeplitz K _ _ _ _ hpq

/-- The transpose `(Matrix.blockLowerToeplitz K)ᵀ` is upper block-triangular with respect to
`Prod.fst`. -/
theorem isUpperBlockTriangularBy_blockLowerToeplitz_transpose {N_t : ℕ} {α β R : Type*} [Zero R]
    (K : Fin N_t → Matrix α β R) :
    (blockLowerToeplitz K)ᵀ.IsUpperBlockTriangularBy Prod.fst Prod.fst :=
  isUpperBlockTriangularBy_transpose_iff.mpr (isLowerBlockTriangularBy_blockLowerToeplitz K)

/-- The conjugate transpose `(Matrix.blockLowerToeplitz K)ᴴ` is upper block-triangular with respect
to `Prod.fst`. -/
theorem isUpperBlockTriangularBy_blockLowerToeplitz_conjTranspose {N_t : ℕ} {α β R : Type*}
    [AddMonoid R] [StarAddMonoid R] (K : Fin N_t → Matrix α β R) :
    (blockLowerToeplitz K)ᴴ.IsUpperBlockTriangularBy Prod.fst Prod.fst :=
  fun p q hpq ↦ by
    simp only [Matrix.conjTranspose_apply,
      isBlockLowerTriangular_blockLowerToeplitz K q.1 p.1 q.2 p.2 hpq, star_zero]

/-- The `(a, b)` scalar `N_t × N_t` lower-triangular Toeplitz block obtained by transposing
`Matrix.blockLowerToeplitz K` into SOTI ordering, defined via `Matrix.toeplitz` with a guarded
nonnegative integer index `.toNat`. -/
@[expose]
def sotiKernelBlock {N_t : ℕ} {α β R : Type*} [Zero R] (K : Fin N_t → Matrix α β R)
    (a : α) (b : β) : Matrix (Fin N_t) (Fin N_t) R :=
  toeplitz N_t fun t ↦
    if h : 0 ≤ -t ∧ (-t).toNat < N_t then K ⟨(-t).toNat, h.2⟩ a b else 0

/-- Definitional expansion of `sotiKernelBlock`. -/
theorem sotiKernelBlock_def {N_t : ℕ} {α β R : Type*} [Zero R] (K : Fin N_t → Matrix α β R)
    (a : α) (b : β) :
    sotiKernelBlock K a b =
      toeplitz N_t (fun t ↦
        if h : 0 ≤ -t ∧ (-t).toNat < N_t then K ⟨(-t).toNat, h.2⟩ a b else 0) := rfl

@[simp, grind =]
theorem sotiKernelBlock_apply {N_t : ℕ} {α β R : Type*} [Zero R] (K : Fin N_t → Matrix α β R)
    (a : α) (b : β) (i j : Fin N_t) :
    sotiKernelBlock K a b i j = if (j : ℕ) ≤ i then K (i - j) a b else 0 := by
  rw [sotiKernelBlock_def, toeplitz_apply]
  by_cases h2 : (j : ℕ) ≤ i
  · have hi : i.1 < N_t := i.isLt
    have h1 : 0 ≤ -((j : ℤ) - (i : ℤ)) ∧ (-((j : ℤ) - (i : ℤ))).toNat < N_t := by omega
    have hsub : ((i - j : Fin N_t) : ℕ) = (-((j : ℤ) - (i : ℤ))).toNat := by
      rw [Fin.val_sub, show N_t - j.1 + i.1 = (i.1 - j.1) + N_t by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [h1, h2, ↓reduceIte]
    exact congrFun (congrFun (congrArg K (Fin.ext hsub.symm)) a) b
  · simp [h2]

/-- Every SOTI block `sotiKernelBlock K a b` is a scalar `N_t × N_t` Toeplitz matrix. -/
theorem isToeplitz_sotiKernelBlock {N_t : ℕ} {α β R : Type*} [Zero R]
    (K : Fin N_t → Matrix α β R) (a : α) (b : β) : (sotiKernelBlock K a b).IsToeplitz := by
  rw [sotiKernelBlock_def]
  exact isToeplitz_toeplitz N_t _

/-- Mapping a zero-preserving function over entries commutes with `sotiKernelBlock`. -/
theorem sotiKernelBlock_map {N_t : ℕ} {α β R S : Type*} [Zero R] [Zero S]
    (K : Fin N_t → Matrix α β R) (a : α) (b : β) (f : R → S) (hf : f 0 = 0) :
    (sotiKernelBlock K a b).map f = sotiKernelBlock (fun k ↦ (K k).map f) a b := by
  ext i j
  simp only [Matrix.map_apply, sotiKernelBlock_apply]
  split_ifs <;> simp [hf]

/-- The `2 N_t` circulant embedding vector of `sotiKernelBlock K a b` is the zero-padded first
column `zeroPadFin N_t (fun i ↦ K i a b)`. -/
theorem circulantEmbedVec_sotiKernelBlock {N_t : ℕ} {α β R : Type*} [Zero R]
    (K : Fin N_t → Matrix α β R) (a : α) (b : β) :
    circulantEmbedVec (sotiKernelBlock K a b) = zeroPadFin N_t (fun i ↦ K i a b) := by
  ext k
  have hk2 := k.isLt
  rcases Nat.lt_trichotomy (k : ℕ) N_t with hlt | heq | hgt
  · have : NeZero N_t := ⟨by omega⟩
    rw [circulantEmbedVec_lt _ hlt, zeroPadFin_lt _ hlt, sotiKernelBlock_apply,
      show (⟨0, Nat.zero_lt_of_lt hlt⟩ : Fin N_t) = 0 from rfl]
    simp
  · rw [circulantEmbedVec_mid _ heq, zeroPadFin_ge _ heq.ge]
  · rw [circulantEmbedVec_gt _ hgt, zeroPadFin_ge _ hgt.le]
    simp [sotiKernelBlock_apply, show ¬ ((2 * N_t - (k : ℕ) : ℕ) ≤ 0) by omega]

/-- Every `(a, b)` block of `prodSwap (blockLowerToeplitz K)` equals
`sotiKernelBlock K a b`. -/
theorem prodSwap_blockLowerToeplitz_block {N_t : ℕ} {α β R : Type*} [Zero R]
    (K : Fin N_t → Matrix α β R) (a : α) (b : β) :
    (Matrix.of fun i j ↦ prodSwap (blockLowerToeplitz K) (a, i) (b, j)) =
      sotiKernelBlock K a b := by
  ext i j
  simp only [Matrix.of_apply, prodSwap_apply, blockLowerToeplitz_apply, sotiKernelBlock_apply]

/-- TOSI ↔ SOTI invariance of the block lower-triangular Toeplitz matvec (`F̃ m̃ = d̃`). -/
theorem prodSwap_blockLowerToeplitz_mulVec {N_t : ℕ} {α β R : Type*} [Fintype β]
    [NonUnitalNonAssocSemiring R] (K : Fin N_t → Matrix α β R) (m : Fin N_t × β → R) :
    prodSwap (blockLowerToeplitz K) *ᵥ (m ∘ Prod.swap) =
      (blockLowerToeplitz K *ᵥ m) ∘ Prod.swap :=
  prodSwap_mulVec (blockLowerToeplitz K) m

/-- SOTI block-sum formula for `prodSwap (blockLowerToeplitz K) *ᵥ mTilde`. -/
theorem prodSwap_blockLowerToeplitz_mulVec_soti {N_t : ℕ} {α β R : Type*} [Fintype β]
    [NonUnitalNonAssocSemiring R] (K : Fin N_t → Matrix α β R) (mTilde : β × Fin N_t → R)
    (a : α) (i : Fin N_t) :
    (prodSwap (blockLowerToeplitz K) *ᵥ mTilde) (a, i) =
      ∑ b : β, (sotiKernelBlock K a b *ᵥ fun j ↦ mTilde (b, j)) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prodSwap_apply, blockLowerToeplitz_apply, sotiKernelBlock_apply]

/-- SOTI block-sum formula for `(prodSwap (blockLowerToeplitz K))ᴴ *ᵥ dTilde`. -/
theorem conjTranspose_prodSwap_blockLowerToeplitz_mulVec_soti {N_t : ℕ} {α β R : Type*}
    [Fintype α] [NonUnitalNonAssocSemiring R] [StarAddMonoid R] (K : Fin N_t → Matrix α β R)
    (dTilde : α × Fin N_t → R) (b : β) (j : Fin N_t) :
    ((prodSwap (blockLowerToeplitz K))ᴴ *ᵥ dTilde) (b, j) =
      ∑ a : α, ((sotiKernelBlock K a b)ᴴ *ᵥ fun i ↦ dTilde (a, i)) j := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, prodSwap_apply, blockLowerToeplitz_apply,
    sotiKernelBlock_apply]

end BlockLowerToeplitz

/-! ### 2. Setup, Forward Matvec, Adjoint Matvec, and `BlockToeplitzDFT` Bridges -/

section Algorithms

private lemma headFin_conjTranspose_unitaryDFT1D_mulVec_sum {ι : Type*} [Fintype ι] (N_t : ℕ)
    (f : ι → Fin (2 * N_t) → ℂ) (i : Fin N_t) :
    headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦ ∑ b : ι, f b k) i =
      ∑ b : ι, headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦ f b k) i := by
  simp only [headFin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_comm

/-- Setup-phase frequency-`k` block spectrum `F̂_k : Matrix α β ℂ`, computed as the padded
`2 N_t` unitary DFT of each SOTI Toeplitz block `sotiKernelBlock K a b` scaled by `√(2 N_t)`
and indexed in TOSI frequency-first order `(k ↦ a, b)`. -/
@[expose]
noncomputable def p2oBlockSpectrum {N_t : ℕ} {α β : Type*} (K : Fin N_t → Matrix α β ℂ)
    (k : Fin (2 * N_t)) : Matrix α β ℂ :=
  Matrix.of fun a b ↦
    (Real.sqrt (2 * N_t) : ℂ) *
      (unitaryDFT1D (2 * N_t) *ᵥ circulantEmbedVec (sotiKernelBlock K a b)) k

/-- Definitional expansion of `p2oBlockSpectrum`. -/
theorem p2oBlockSpectrum_def {N_t : ℕ} {α β : Type*} (K : Fin N_t → Matrix α β ℂ)
    (k : Fin (2 * N_t)) :
    p2oBlockSpectrum K k =
      Matrix.of fun a b ↦
        (Real.sqrt (2 * N_t) : ℂ) *
          (unitaryDFT1D (2 * N_t) *ᵥ circulantEmbedVec (sotiKernelBlock K a b)) k := rfl

@[simp, grind =]
theorem p2oBlockSpectrum_apply {N_t : ℕ} {α β : Type*} (K : Fin N_t → Matrix α β ℂ)
    (k : Fin (2 * N_t)) (a : α) (b : β) :
    p2oBlockSpectrum K k a b =
      (Real.sqrt (2 * N_t) : ℂ) *
        (unitaryDFT1D (2 * N_t) *ᵥ circulantEmbedVec (sotiKernelBlock K a b)) k := rfl

/-- Explicit zero-padded first-column DFT expression for `p2oBlockSpectrum`. -/
theorem p2oBlockSpectrum_eq_zeroPadFin {N_t : ℕ} {α β : Type*} (K : Fin N_t → Matrix α β ℂ)
    (k : Fin (2 * N_t)) (a : α) (b : β) :
    p2oBlockSpectrum K k a b =
      (Real.sqrt (2 * N_t) : ℂ) *
        (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun i ↦ K i a b)) k := by
  rw [p2oBlockSpectrum_apply, circulantEmbedVec_sotiKernelBlock]

/-- Complexified frequency-`k` block spectrum of a real kernel family
`K : Fin N_t → Matrix α β ℝ`. -/
@[expose]
noncomputable def p2oBlockSpectrumReal {N_t : ℕ} {α β : Type*} (K : Fin N_t → Matrix α β ℝ)
    (k : Fin (2 * N_t)) : Matrix α β ℂ :=
  p2oBlockSpectrum (fun t ↦ (K t).map Complex.ofReal) k

/-- Definitional expansion of `p2oBlockSpectrumReal`. -/
theorem p2oBlockSpectrumReal_def {N_t : ℕ} {α β : Type*} (K : Fin N_t → Matrix α β ℝ)
    (k : Fin (2 * N_t)) :
    p2oBlockSpectrumReal K k =
      p2oBlockSpectrum (fun t ↦ (K t).map Complex.ofReal) k := rfl

@[simp, grind =]
theorem p2oBlockSpectrumReal_apply {N_t : ℕ} {α β : Type*} (K : Fin N_t → Matrix α β ℝ)
    (k : Fin (2 * N_t)) (a : α) (b : β) :
    p2oBlockSpectrumReal K k a b =
      (Real.sqrt (2 * N_t) : ℂ) *
        (unitaryDFT1D (2 * N_t) *ᵥ
          (Complex.ofReal ∘ circulantEmbedVec (sotiKernelBlock K a b))) k := by
  rw [p2oBlockSpectrumReal_def, p2oBlockSpectrum_apply,
    ← sotiKernelBlock_map K a b Complex.ofReal Complex.ofReal_zero,
    circulantEmbedVec_map Complex.ofReal Complex.ofReal_zero]

/-- Conjugate symmetry of the block spectrum of a real kernel family:
`star (p2oBlockSpectrumReal K k a b) = p2oBlockSpectrumReal K (-k) a b`. -/
theorem star_p2oBlockSpectrumReal {N_t : ℕ} {α β : Type*} (K : Fin N_t → Matrix α β ℝ)
    (k : Fin (2 * N_t)) (a : α) (b : β) :
    star (p2oBlockSpectrumReal K k a b) = p2oBlockSpectrumReal K (-k) a b := by
  rcases Nat.eq_zero_or_pos N_t with rfl | hNt
  · exact k.elim0
  · have hne : NeZero (2 * N_t) := ⟨by omega⟩
    have hst :=
      star_sqrt_mul_unitaryDFT1D_mulVec_real (circulantEmbedVec (sotiKernelBlock K a b)) k
    rw [Nat.cast_mul, Nat.cast_ofNat] at hst
    rw [p2oBlockSpectrumReal_apply, p2oBlockSpectrumReal_apply]
    exact hst

/-- Each `2 N_t` embedding block `Matrix.blockToeplitzEmbedBlocks (Matrix.blockLowerToeplitz K) r`
agrees entrywise with `Matrix.circulantEmbedVec (sotiKernelBlock K a b) r`. -/
theorem blockToeplitzEmbedBlocks_blockLowerToeplitz_apply {N_t : ℕ} {α β R : Type*} [Zero R]
    (K : Fin N_t → Matrix α β R) (r : Fin (2 * N_t)) (a : α) (b : β) :
    blockToeplitzEmbedBlocks (blockLowerToeplitz K) r a b =
      circulantEmbedVec (sotiKernelBlock K a b) r := by
  have hk2 := r.isLt
  rcases Nat.lt_trichotomy (r : ℕ) N_t with hlt | heq | hgt
  · rw [blockToeplitzEmbedBlocks_of_lt _ hlt, Matrix.of_apply, blockLowerToeplitz_apply,
      circulantEmbedVec_lt _ hlt, sotiKernelBlock_apply]
  · rw [blockToeplitzEmbedBlocks_of_eq _ heq, circulantEmbedVec_mid _ heq]; rfl
  · rw [blockToeplitzEmbedBlocks_of_gt _ hgt, Matrix.of_apply, blockLowerToeplitz_apply,
      circulantEmbedVec_gt _ hgt, sotiKernelBlock_apply]

/-- `p2oBlockSpectrum K k` coincides with `Matrix.blockFourierBlocks` applied to the canonical
`2 N_t × 2 N_t` block-circulant embedding `Matrix.blockToeplitzEmbed (Matrix.blockLowerToeplitz K)`.
-/
theorem p2oBlockSpectrum_eq_blockFourierBlocks {N_t : ℕ} [NeZero N_t] {α β : Type*}
    (K : Fin N_t → Matrix α β ℂ) (k : Fin (2 * N_t)) :
    p2oBlockSpectrum K k =
      blockFourierBlocks (blockToeplitzEmbed (blockLowerToeplitz K)) k := by
  ext a b
  rw [p2oBlockSpectrum_apply, blockFourierBlocks_apply, Nat.cast_mul, Nat.cast_ofNat]
  congr 2; ext r
  rw [blockToeplitzEmbed_apply, sub_zero, blockToeplitzEmbedBlocks_blockLowerToeplitz_apply]

/-- `p2oBlockSpectrum K k` equals `Matrix.blockCirculantFreq` of the `BlockToeplitzDFT` embedding
blocks evaluated at the negated mode `-k`. -/
theorem p2oBlockSpectrum_eq_blockCirculantFreq {N_t : ℕ} [NeZero N_t] {α β : Type*}
    (K : Fin N_t → Matrix α β ℂ) (k : Fin (2 * N_t)) :
    p2oBlockSpectrum K k =
      blockCirculantFreq (blockToeplitzEmbedBlocks (blockLowerToeplitz K)) (-k) := by
  rw [p2oBlockSpectrum_eq_blockFourierBlocks, blockToeplitzEmbed_def,
    blockFourierBlocks_blockCirculant]

/-- Forward 5-step FFT matrix-vector multiplication pipeline for block lower-triangular Toeplitz
operators: (1) SOTI batched padded `2 N_t` unitary DFT of `m`, (2) `Prod.swap` reindexing to
TOSI frequency-first coordinates `(k, b)`, (3) batched frequency-block product
`Matrix.blockDiagRect P *ᵥ ...`, (4) `Prod.swap` back to SOTI with batched `2 N_t` unitary IFFT,
and (5) prefix truncation via `headFin N_t` back to TOSI `(i, a)`. -/
@[expose]
noncomputable def p2oFFTForwardVec {α β : Type*} [Fintype β] (N_t : ℕ)
    (P : Fin (2 * N_t) → Matrix α β ℂ) (m : Fin N_t × β → ℂ) : Fin N_t × α → ℂ :=
  let mHatSOTI : β × Fin (2 * N_t) → ℂ := fun q ↦
    (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun j ↦ m (j, q.1))) q.2
  let mHatTOSI : Fin (2 * N_t) × β → ℂ := mHatSOTI ∘ Prod.swap
  let dHatTOSI : Fin (2 * N_t) × α → ℂ := blockDiagRect P *ᵥ mHatTOSI
  let dHatSOTI : α × Fin (2 * N_t) → ℂ := dHatTOSI ∘ Prod.swap
  let dSOTI : α × Fin N_t → ℂ := fun q ↦
    headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦ dHatSOTI (q.1, k)) q.2
  dSOTI ∘ Prod.swap

/-- Definitional expansion of `p2oFFTForwardVec`. -/
theorem p2oFFTForwardVec_def {α β : Type*} [Fintype β] (N_t : ℕ)
    (P : Fin (2 * N_t) → Matrix α β ℂ) (m : Fin N_t × β → ℂ) :
    p2oFFTForwardVec N_t P m =
      (fun q : α × Fin N_t ↦
        headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦
          (blockDiagRect P *ᵥ
            ((fun p : β × Fin (2 * N_t) ↦
              (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun j ↦ m (j, p.1))) p.2) ∘
              Prod.swap)) (k, q.1)) q.2) ∘ Prod.swap := rfl

/-- Componentwise evaluation formula for `p2oFFTForwardVec`. -/
theorem p2oFFTForwardVec_apply {α β : Type*} [Fintype β] (N_t : ℕ)
    (P : Fin (2 * N_t) → Matrix α β ℂ) (m : Fin N_t × β → ℂ) (p : Fin N_t × α) :
    p2oFFTForwardVec N_t P m p =
      headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦
        (blockDiagRect P *ᵥ fun q ↦
          (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun j ↦ m (j, q.2))) q.1) (k, p.2)) p.1 :=
  rfl

/-- Adjoint 5-step FFT matrix-vector multiplication pipeline reusing the precomputed forward
block spectrum `P`, replacing `Matrix.blockDiagRect P` with `(Matrix.blockDiagRect P)ᴴ` in the
frequency-domain block-diagonal product step. -/
@[expose]
noncomputable def p2oFFTAdjointVec {α β : Type*} [Fintype α] (N_t : ℕ)
    (P : Fin (2 * N_t) → Matrix α β ℂ) (d : Fin N_t × α → ℂ) : Fin N_t × β → ℂ :=
  let dHatSOTI : α × Fin (2 * N_t) → ℂ := fun p ↦
    (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun i ↦ d (i, p.1))) p.2
  let dHatTOSI : Fin (2 * N_t) × α → ℂ := dHatSOTI ∘ Prod.swap
  let mHatTOSI : Fin (2 * N_t) × β → ℂ := (blockDiagRect P)ᴴ *ᵥ dHatTOSI
  let mHatSOTI : β × Fin (2 * N_t) → ℂ := mHatTOSI ∘ Prod.swap
  let mSOTI : β × Fin N_t → ℂ := fun p ↦
    headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦ mHatSOTI (p.1, k)) p.2
  mSOTI ∘ Prod.swap

/-- Definitional expansion of `p2oFFTAdjointVec`. -/
theorem p2oFFTAdjointVec_def {α β : Type*} [Fintype α] (N_t : ℕ)
    (P : Fin (2 * N_t) → Matrix α β ℂ) (d : Fin N_t × α → ℂ) :
    p2oFFTAdjointVec N_t P d =
      (fun p : β × Fin N_t ↦
        headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦
          ((blockDiagRect P)ᴴ *ᵥ
            ((fun q : α × Fin (2 * N_t) ↦
              (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun i ↦ d (i, q.1))) q.2) ∘
              Prod.swap)) (k, p.1)) p.2) ∘ Prod.swap := rfl

/-- Componentwise evaluation formula for `p2oFFTAdjointVec`. -/
theorem p2oFFTAdjointVec_apply {α β : Type*} [Fintype α] (N_t : ℕ)
    (P : Fin (2 * N_t) → Matrix α β ℂ) (d : Fin N_t × α → ℂ) (q : Fin N_t × β) :
    p2oFFTAdjointVec N_t P d q =
      headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦
        ((blockDiagRect P)ᴴ *ᵥ fun p ↦
          (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun i ↦ d (i, p.2))) p.1) (k, q.2)) q.1 :=
  rfl

/-- **Exactness of the forward block-Toeplitz FFT matvec**: for any `N_t : ℕ` and block family
`K : Fin N_t → Matrix α β ℂ`,
`p2oFFTForwardVec N_t (p2oBlockSpectrum K) m = blockLowerToeplitz K *ᵥ m`. -/
theorem p2oFFTForwardVec_eq_mulVec {N_t : ℕ} {α β : Type*} [Fintype β]
    (K : Fin N_t → Matrix α β ℂ) (m : Fin N_t × β → ℂ) :
    p2oFFTForwardVec N_t (p2oBlockSpectrum K) m = blockLowerToeplitz K *ᵥ m := by
  ext ⟨i, a⟩
  rw [p2oFFTForwardVec_apply]
  have hdiag : ∀ k : Fin (2 * N_t),
      (blockDiagRect (p2oBlockSpectrum K) *ᵥ fun q ↦
        (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun j ↦ m (j, q.2))) q.1) (k, a) =
        ∑ b : β, p2oBlockSpectrum K k a b *
          (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun j ↦ m (j, b))) k := fun k ↦
    blockDiagRect_mulVec_apply_eq_sum _ _ k a
  simp_rw [hdiag, headFin_conjTranspose_unitaryDFT1D_mulVec_sum]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have htoep : headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦
      p2oBlockSpectrum K k a b *
        (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun j ↦ m (j, b))) k) i =
      (sotiKernelBlock K a b *ᵥ fun j ↦ m (j, b)) i := by
    simp_rw [p2oBlockSpectrum_apply]
    exact congrFun ((isToeplitz_sotiKernelBlock K a b).mulVec_eq_headFin_unitaryDFT1D
      (fun j ↦ m (j, b))).symm i
  rw [htoep, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sotiKernelBlock_apply, blockLowerToeplitz_apply]

/-- **Exactness of the adjoint block-Toeplitz FFT matvec**: reusing the identical precomputed
forward block spectrum `p2oBlockSpectrum K`,
`p2oFFTAdjointVec N_t (p2oBlockSpectrum K) d = (blockLowerToeplitz K)ᴴ *ᵥ d`. -/
theorem p2oFFTAdjointVec_eq_conjTranspose_mulVec {N_t : ℕ} {α β : Type*} [Fintype α]
    (K : Fin N_t → Matrix α β ℂ) (d : Fin N_t × α → ℂ) :
    p2oFFTAdjointVec N_t (p2oBlockSpectrum K) d = (blockLowerToeplitz K)ᴴ *ᵥ d := by
  ext ⟨j, b⟩
  rw [p2oFFTAdjointVec_apply]
  have hdiag : ∀ k : Fin (2 * N_t),
      ((blockDiagRect (p2oBlockSpectrum K))ᴴ *ᵥ fun p ↦
        (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun i ↦ d (i, p.2))) p.1) (k, b) =
        ∑ a : α, star (p2oBlockSpectrum K k a b) *
          (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun i ↦ d (i, a))) k := fun k ↦
    conjTranspose_blockDiagRect_mulVec_apply_eq_sum _ _ k b
  simp_rw [hdiag, headFin_conjTranspose_unitaryDFT1D_mulVec_sum]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have htoep : headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦
      star (p2oBlockSpectrum K k a b) *
        (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun i ↦ d (i, a))) k) j =
      ((sotiKernelBlock K a b)ᴴ *ᵥ fun i ↦ d (i, a)) j := by
    simp_rw [p2oBlockSpectrum_apply]
    exact congrFun
      ((isToeplitz_sotiKernelBlock K a b).conjTranspose_mulVec_eq_headFin_unitaryDFT1D
        (fun i ↦ d (i, a))).symm j
  rw [htoep, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, sotiKernelBlock_apply, blockLowerToeplitz_apply]

/-- SOTI input/output form of the exact forward block-Toeplitz FFT matrix-vector product. -/
theorem p2oFFTForwardVec_soti_eq_mulVec {N_t : ℕ} {α β : Type*} [Fintype β]
    (K : Fin N_t → Matrix α β ℂ) (mTilde : β × Fin N_t → ℂ) :
    (p2oFFTForwardVec N_t (p2oBlockSpectrum K) (mTilde ∘ Prod.swap)) ∘ Prod.swap =
      prodSwap (blockLowerToeplitz K) *ᵥ mTilde := by
  rw [p2oFFTForwardVec_eq_mulVec, ← prodSwap_mulVec']

/-- SOTI input/output form of the exact adjoint block-Toeplitz FFT matrix-vector product. -/
theorem p2oFFTAdjointVec_soti_eq_conjTranspose_mulVec {N_t : ℕ} {α β : Type*} [Fintype α]
    (K : Fin N_t → Matrix α β ℂ) (dTilde : α × Fin N_t → ℂ) :
    (p2oFFTAdjointVec N_t (p2oBlockSpectrum K) (dTilde ∘ Prod.swap)) ∘ Prod.swap =
      (prodSwap (blockLowerToeplitz K))ᴴ *ᵥ dTilde := by
  rw [p2oFFTAdjointVec_eq_conjTranspose_mulVec, prodSwap_conjTranspose, ← prodSwap_mulVec']

/-- Real-matrix forward bridge: `(blockLowerToeplitz K *ᵥ m)` embeds into `ℂ` via
`p2oFFTForwardVec N_t (p2oBlockSpectrumReal K)`. -/
theorem ofReal_blockLowerToeplitz_mulVec_eq_p2oFFTForwardVec {N_t : ℕ} {α β : Type*} [Fintype β]
    (K : Fin N_t → Matrix α β ℝ) (m : Fin N_t × β → ℝ) :
    (fun p ↦ ((blockLowerToeplitz K *ᵥ m) p : ℂ)) =
      p2oFFTForwardVec N_t (p2oBlockSpectrumReal K) (fun q ↦ (m q : ℂ)) := by
  rw [show p2oBlockSpectrumReal K =
      p2oBlockSpectrum (fun t ↦ (K t).map Complex.ofReal) from
      funext fun k ↦ p2oBlockSpectrumReal_def K k,
    p2oFFTForwardVec_eq_mulVec]
  ext p
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [blockLowerToeplitz_def, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

/-- Real-matrix transpose bridge: `(blockLowerToeplitz K)ᵀ *ᵥ d` embeds into `ℂ` via
`p2oFFTAdjointVec N_t (p2oBlockSpectrumReal K)`. -/
theorem ofReal_transpose_blockLowerToeplitz_mulVec_eq_p2oFFTAdjointVec {N_t : ℕ} {α β : Type*}
    [Fintype α] (K : Fin N_t → Matrix α β ℝ) (d : Fin N_t × α → ℝ) :
    (fun q ↦ (((blockLowerToeplitz K)ᵀ *ᵥ d) q : ℂ)) =
      p2oFFTAdjointVec N_t (p2oBlockSpectrumReal K) (fun p ↦ (d p : ℂ)) := by
  rw [show p2oBlockSpectrumReal K =
      p2oBlockSpectrum (fun t ↦ (K t).map Complex.ofReal) from
      funext fun k ↦ p2oBlockSpectrumReal_def K k,
    p2oFFTAdjointVec_eq_conjTranspose_mulVec]
  ext q
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, blockLowerToeplitz_def,
    Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

/-- Cross-bridge linking the paper's negative-phase `p2oFFTForwardVec` to `BlockToeplitzDFT`'s
positive-phase `Matrix.mulVec_blockToeplitz_complex_eq_fft`. -/
theorem p2oFFTForwardVec_eq_blockToeplitzDFT {N_t : ℕ} [NeZero N_t] {α β : Type*} [Fintype β]
    (K : Fin N_t → Matrix α β ℂ) (m : Fin N_t × β → ℂ) (i : Fin N_t) (a : α) :
    p2oFFTForwardVec N_t (p2oBlockSpectrum K) m (i, a) =
      ((posDFTMatrix (2 * N_t))ᴴ *ᵥ fun k ↦
        (blockCirculantFreq (blockToeplitzEmbedBlocks (blockLowerToeplitz K)) k *ᵥ fun b ↦
          (posDFTMatrix (2 * N_t) *ᵥ fun q ↦ zeroPadBlock m (q, b)) k) a)
        (Fin.castLE (Nat.le_mul_of_pos_left N_t two_pos) i) := by
  rw [p2oFFTForwardVec_eq_mulVec,
    mulVec_blockToeplitz_complex_eq_fft (isBlockToeplitz_blockLowerToeplitz K) m i a]

/-- Cross-bridge linking the paper's negative-phase `p2oFFTAdjointVec` to `BlockToeplitzDFT`'s
positive-phase `Matrix.conjTranspose_mulVec_blockToeplitz_complex_eq_fft`. -/
theorem p2oFFTAdjointVec_eq_blockToeplitzDFT {N_t : ℕ} [NeZero N_t] {α β : Type*} [Fintype α]
    (K : Fin N_t → Matrix α β ℂ) (d : Fin N_t × α → ℂ) (j : Fin N_t) (b : β) :
    p2oFFTAdjointVec N_t (p2oBlockSpectrum K) d (j, b) =
      ((posDFTMatrix (2 * N_t))ᴴ *ᵥ fun k ↦
        ((blockCirculantFreq (blockToeplitzEmbedBlocks (blockLowerToeplitz K)) k)ᴴ *ᵥ fun a ↦
          (posDFTMatrix (2 * N_t) *ᵥ fun p ↦ zeroPadBlock d (p, a)) k) b)
        (Fin.castLE (Nat.le_mul_of_pos_left N_t two_pos) j) := by
  rw [p2oFFTAdjointVec_eq_conjTranspose_mulVec,
    conjTranspose_mulVec_blockToeplitz_complex_eq_fft
      (isBlockToeplitz_blockLowerToeplitz K) d j b]

end Algorithms

/-! ### 3. Appendix A Alternate EWP+Reduction Algorithm and I/O Comparison -/

section AppendixEWP

/-- Frequency-wise elementwise product (EWP) for SOTI block `(a, b)` at frequency `k`:
`P k a b * mHat (b, k)`. -/
@[expose]
def p2oEWPBlockVec {κ α β R : Type*} [Mul R] (P : κ → Matrix α β R) (mHat : β × κ → R)
    (a : α) (b : β) (k : κ) : R :=
  P k a b * mHat (b, k)

/-- Definitional expansion of `p2oEWPBlockVec`. -/
theorem p2oEWPBlockVec_def {κ α β R : Type*} [Mul R] (P : κ → Matrix α β R) (mHat : β × κ → R)
    (a : α) (b : β) (k : κ) :
    p2oEWPBlockVec P mHat a b k = P k a b * mHat (b, k) := rfl

@[simp, grind =]
theorem p2oEWPBlockVec_apply {κ α β R : Type*} [Mul R] (P : κ → Matrix α β R)
    (mHat : β × κ → R) (a : α) (b : β) (k : κ) :
    p2oEWPBlockVec P mHat a b k = P k a b * mHat (b, k) := rfl

/-- Each EWP vector `p2oEWPBlockVec P mHat a b` equals the diagonal matrix-vector product
`diagonal (fun r ↦ P r a b) *ᵥ (fun r ↦ mHat (b, r))`. -/
theorem p2oEWPBlockVec_eq_diagonal_mulVec {κ α β R : Type*} [DecidableEq κ] [Fintype κ]
    [NonUnitalNonAssocSemiring R] (P : κ → Matrix α β R) (mHat : β × κ → R) (a : α) (b : β) :
    p2oEWPBlockVec P mHat a b = diagonal (fun r ↦ P r a b) *ᵥ fun r ↦ mHat (b, r) := by
  ext k
  rw [p2oEWPBlockVec_apply, Matrix.mulVec_diagonal]

/-- Alternate forward local frequency-domain matvec in SOTI ordering: compute elementwise
products per `(a, b)` block and reduce by summing over `b : β`. -/
@[expose]
def p2oEWPReduceForward {κ α β R : Type*} [Fintype β] [AddCommMonoid R] [Mul R]
    (P : κ → Matrix α β R) (mHat : β × κ → R) : α × κ → R :=
  fun q ↦ ∑ b : β, p2oEWPBlockVec P mHat q.1 b q.2

/-- Definitional expansion of `p2oEWPReduceForward`. -/
theorem p2oEWPReduceForward_def {κ α β R : Type*} [Fintype β] [AddCommMonoid R] [Mul R]
    (P : κ → Matrix α β R) (mHat : β × κ → R) :
    p2oEWPReduceForward P mHat = fun q ↦ ∑ b : β, p2oEWPBlockVec P mHat q.1 b q.2 := rfl

@[simp, grind =]
theorem p2oEWPReduceForward_apply {κ α β R : Type*} [Fintype β] [AddCommMonoid R] [Mul R]
    (P : κ → Matrix α β R) (mHat : β × κ → R) (q : α × κ) :
    p2oEWPReduceForward P mHat q = ∑ b : β, P q.2 q.1 b * mHat (b, q.2) := rfl

/-- Alternate adjoint local frequency-domain matvec in SOTI ordering: conjugate entries of `P`
before computing elementwise products and reduce by summing over `a : α`. -/
@[expose]
def p2oEWPReduceAdjoint {κ α β R : Type*} [Fintype α] [AddCommMonoid R] [Mul R] [Star R]
    (P : κ → Matrix α β R) (dHat : α × κ → R) : β × κ → R :=
  fun q ↦ ∑ a : α, star (P q.2 a q.1) * dHat (a, q.2)

/-- Definitional expansion of `p2oEWPReduceAdjoint`. -/
theorem p2oEWPReduceAdjoint_def {κ α β R : Type*} [Fintype α] [AddCommMonoid R] [Mul R] [Star R]
    (P : κ → Matrix α β R) (dHat : α × κ → R) :
    p2oEWPReduceAdjoint P dHat = fun q ↦ ∑ a : α, star (P q.2 a q.1) * dHat (a, q.2) := rfl

@[simp, grind =]
theorem p2oEWPReduceAdjoint_apply {κ α β R : Type*} [Fintype α] [AddCommMonoid R] [Mul R] [Star R]
    (P : κ → Matrix α β R) (dHat : α × κ → R) (q : β × κ) :
    p2oEWPReduceAdjoint P dHat q = ∑ a : α, star (P q.2 a q.1) * dHat (a, q.2) := rfl

/-- `p2oEWPReduceAdjoint P` equals `p2oEWPReduceForward` applied to `(P k)ᴴ`. -/
theorem p2oEWPReduceAdjoint_eq_forward_conjTranspose {κ α β R : Type*} [Fintype α]
    [AddCommMonoid R] [Mul R] [Star R] (P : κ → Matrix α β R) (dHat : α × κ → R) :
    p2oEWPReduceAdjoint P dHat = p2oEWPReduceForward (fun k ↦ (P k)ᴴ) dHat := rfl

/-- **Exact equivalence between EWP+reduction and SBGEMV (`Matrix.blockDiagRect`)** for the
forward frequency-domain matvec. -/
theorem p2oEWPReduceForward_eq_blockDiagRect_mulVec {κ α β R : Type*} [DecidableEq κ]
    [Fintype κ] [Fintype β] [NonUnitalNonAssocSemiring R] (P : κ → Matrix α β R)
    (mHatTOSI : κ × β → R) :
    p2oEWPReduceForward P (mHatTOSI ∘ Prod.swap) =
      (blockDiagRect P *ᵥ mHatTOSI) ∘ Prod.swap := by
  ext ⟨a, k⟩
  rw [Function.comp_apply, blockDiagRect_mulVec_eq_sum_diagonal_mulVec, Finset.sum_apply,
    p2oEWPReduceForward_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  rfl

/-- **Exact equivalence between EWP+reduction and conjugated SBGEMV** for the adjoint
frequency-domain matvec. -/
theorem p2oEWPReduceAdjoint_eq_conjTranspose_blockDiagRect_mulVec {κ α β R : Type*}
    [DecidableEq κ] [Fintype κ] [Fintype α] [NonUnitalNonAssocSemiring R] [StarAddMonoid R]
    (P : κ → Matrix α β R) (dHatTOSI : κ × α → R) :
    p2oEWPReduceAdjoint P (dHatTOSI ∘ Prod.swap) =
      ((blockDiagRect P)ᴴ *ᵥ dHatTOSI) ∘ Prod.swap := by
  ext ⟨b, k⟩
  rw [Function.comp_apply, conjTranspose_blockDiagRect_mulVec_eq_sum_diagonal_mulVec,
    Finset.sum_apply, p2oEWPReduceAdjoint_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [diagonal_conjTranspose, Matrix.mulVec_diagonal, Pi.star_apply]
  rfl

/-- Replacing the SBGEMV step in `p2oFFTForwardVec` with `p2oEWPReduceForward` produces the exact
same vector. -/
theorem p2oFFTForwardVec_eq_ewpReduce {α β : Type*} [Fintype β] (N_t : ℕ)
    (P : Fin (2 * N_t) → Matrix α β ℂ) (m : Fin N_t × β → ℂ) :
    p2oFFTForwardVec N_t P m =
      (fun q : α × Fin N_t ↦
        headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦
          p2oEWPReduceForward P (fun p ↦
            (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun j ↦ m (j, p.1))) p.2)
            (q.1, k)) q.2) ∘ Prod.swap := by
  ext ⟨i, a⟩
  rw [p2oFFTForwardVec_apply, Function.comp_apply]
  congr 2; ext k
  have h := congrFun (p2oEWPReduceForward_eq_blockDiagRect_mulVec P (fun q ↦
    (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun j ↦ m (j, q.2))) q.1)) (a, k)
  exact h.symm

/-- Replacing the conjugated SBGEMV step in `p2oFFTAdjointVec` with `p2oEWPReduceAdjoint` produces
the exact same vector. -/
theorem p2oFFTAdjointVec_eq_ewpReduce {α β : Type*} [Fintype α] (N_t : ℕ)
    (P : Fin (2 * N_t) → Matrix α β ℂ) (d : Fin N_t × α → ℂ) :
    p2oFFTAdjointVec N_t P d =
      (fun p : β × Fin N_t ↦
        headFin N_t ((unitaryDFT1D (2 * N_t))ᴴ *ᵥ fun k ↦
          p2oEWPReduceAdjoint P (fun q ↦
            (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun i ↦ d (i, q.1))) q.2)
            (p.1, k)) p.2) ∘ Prod.swap := by
  ext ⟨j, b⟩
  rw [p2oFFTAdjointVec_apply, Function.comp_apply]
  congr 2; ext k
  have h := congrFun (p2oEWPReduceAdjoint_eq_conjTranspose_blockDiagRect_mulVec P (fun q ↦
    (unitaryDFT1D (2 * N_t) *ᵥ zeroPadFin N_t (fun i ↦ d (i, q.2))) q.1)) (b, k)
  exact h.symm

/-- Device-memory I/O comparison: SBGEMV (1 matrix + 4 vector transfers) performs strictly fewer
memory transfers than EWP + local reduction (3 matrix + 2 vector transfers) if and only if the
vector size `V` is strictly smaller than the matrix size `M`. -/
theorem sbgemv_io_lt_ewp_iff {M V : ℕ} : 1 * M + 4 * V < 3 * M + 2 * V ↔ V < M := by omega

/-- Real-valued version of the SBGEMV vs EWP+reduction device-memory I/O inequality. -/
theorem sbgemv_io_lt_ewp_iff_real {M V : ℝ} : 1 * M + 4 * V < 3 * M + 2 * V ↔ V < M := by
  constructor <;> intro h <;> linarith

/-- Tensor-dimension corollary of `sbgemv_io_lt_ewp_iff`: for `0 < N_t` and `N_d + N_m < N_d * N_m`
(e.g. `N_d ≥ 2`, `N_m ≥ 3`), SBGEMV incurs strictly fewer memory I/O transfers than EWP+reduction.
-/
theorem sbgemv_io_lt_ewp_of_dims {N_t N_d N_m : ℕ} (ht : 0 < N_t)
    (hdim : N_d + N_m < N_d * N_m) :
    let M := 2 * N_t * N_d * N_m
    let V := 2 * N_t * (N_d + N_m)
    1 * M + 4 * V < 3 * M + 2 * V := by
  dsimp only
  rw [sbgemv_io_lt_ewp_iff, show 2 * N_t * N_d * N_m = 2 * N_t * (N_d * N_m) by ring]
  exact Nat.mul_lt_mul_of_pos_left hdim (by omega)

end AppendixEWP

/-! ### 4. Source Discrepancy Counterexamples and `[Nontrivial]` Witnesses -/

section ErrataAndWitnesses

private lemma inv_sqrt_two_mul_eq_inv_mul_sqrt (n : ℕ) (hn : 0 < n) :
    (Real.sqrt (2 * (n : ℝ)) : ℂ)⁻¹ =
      (2 * (n : ℂ))⁻¹ * (Real.sqrt (2 * (n : ℝ)) : ℂ) := by
  have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hsqrt_ne : (Real.sqrt (2 * (n : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (Real.sqrt (2 * (n : ℝ)) : ℂ) * (Real.sqrt (2 * (n : ℝ)) : ℂ) = 2 * (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    push_cast; rfl
  rw [← hsq, mul_inv, mul_assoc, inv_mul_cancel₀ hsqrt_ne, mul_one]

private lemma half_ne_natCast {n : ℕ} (_hn : 0 < n) : (1 / 2 : ℂ) ≠ (n : ℂ) := by
  intro heq
  have h2 : (1 : ℂ) = 2 * (n : ℂ) := by linear_combination 2 * heq
  norm_cast at h2
  omega

/-- Counterexample showing for every `n ≥ 1` that scaling by `(Real.sqrt (2 * n))⁻¹` instead of
`Real.sqrt (2 * n)` in the unitary `2n`-point DFT Toeplitz matvec formula fails: taking
`M_toep = Matrix.of (fun _ _ ↦ 1)` and `x = fun _ ↦ 1` under `unitaryDFT1D (2 * n)`, the
`(2n)^{-1/2}` eigenvalue expression yields `1 / 2 ≠ n = (M_toep *ᵥ x) 0`. -/
theorem toeplitz_inv_sqrt_unitaryDFT1D_ne_mulVec (n : ℕ) (hn : 0 < n) :
    let M_toep : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
    let x : Fin n → ℂ := fun _ ↦ 1
    M_toep.IsToeplitz ∧
      headFin n ((unitaryDFT1D (2 * n))ᴴ *ᵥ (fun k ↦
        ((Real.sqrt (2 * n) : ℂ)⁻¹ *
          (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec M_toep) k) *
        (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k)) ⟨0, hn⟩ = (1 / 2 : ℂ) ∧
      (M_toep *ᵥ x) ⟨0, hn⟩ = (n : ℂ) ∧
      (1 / 2 : ℂ) ≠ (n : ℂ) := by
  dsimp only
  let M_toep : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
  let x : Fin n → ℂ := fun _ ↦ 1
  have hT : M_toep.IsToeplitz := fun _ _ _ _ _ ↦ rfl
  have hsum : (M_toep *ᵥ x) ⟨0, hn⟩ = (n : ℂ) := by
    simp [M_toep, x, Matrix.mulVec, dotProduct]
  have hvec : (fun k : Fin (2 * n) ↦
      ((Real.sqrt (2 * n) : ℂ)⁻¹ *
        (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec M_toep) k) *
      (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k) =
      (2 * (n : ℂ))⁻¹ • (fun k ↦
        (Real.sqrt (2 * n) : ℂ) *
          (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec M_toep) k *
        (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k) := by
    ext k
    rw [inv_sqrt_two_mul_eq_inv_mul_sqrt n hn, Pi.smul_apply, smul_eq_mul]
    ring
  have hmul : headFin n ((unitaryDFT1D (2 * n))ᴴ *ᵥ (fun k ↦
      ((Real.sqrt (2 * n) : ℂ)⁻¹ *
        (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec M_toep) k) *
      (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k)) ⟨0, hn⟩ = (1 / 2 : ℂ) := by
    rw [hvec, mulVec_smul, headFin_smul, Pi.smul_apply, smul_eq_mul,
      ← hT.mulVec_eq_headFin_unitaryDFT1D x, hsum]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  exact ⟨hT, hmul, hsum, half_ne_natCast hn⟩

/-- Counterexample showing for every `n ≥ 1` that scaling by `(Real.sqrt (2 * n))⁻¹` instead of
`Real.sqrt (2 * n)` in the positive-phase unitary `2n`-point DFT Toeplitz matvec formula fails:
taking `M_toep = Matrix.of (fun _ _ ↦ 1)` and `x = fun _ ↦ 1` under `posDFTMatrix (2 * n)`, the
`(2n)^{-1/2}` expression yields `1 / 2 ≠ n = (M_toep *ᵥ x) 0`. -/
theorem toeplitz_inv_sqrt_posDFTMatrix_ne_mulVec (n : ℕ) (hn : 0 < n) :
    let M_toep : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
    let x : Fin n → ℂ := fun _ ↦ 1
    M_toep.IsToeplitz ∧
      headFin n ((posDFTMatrix (2 * n))ᴴ *ᵥ (fun k ↦
        ((Real.sqrt (2 * n) : ℂ)⁻¹ *
          (posDFTMatrix (2 * n) *ᵥ circulantEmbedVec M_toep) k) *
        (posDFTMatrix (2 * n) *ᵥ zeroPadFin n x) k)) ⟨0, hn⟩ = (1 / 2 : ℂ) ∧
      (M_toep *ᵥ x) ⟨0, hn⟩ = (n : ℂ) ∧
      (1 / 2 : ℂ) ≠ (n : ℂ) := by
  dsimp only
  let M_toep : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
  let x : Fin n → ℂ := fun _ ↦ 1
  have hT : M_toep.IsToeplitz := fun _ _ _ _ _ ↦ rfl
  have hsum : (M_toep *ᵥ x) ⟨0, hn⟩ = (n : ℂ) := by
    simp [M_toep, x, Matrix.mulVec, dotProduct]
  have hvec : (fun k : Fin (2 * n) ↦
      ((Real.sqrt (2 * n) : ℂ)⁻¹ *
        (posDFTMatrix (2 * n) *ᵥ circulantEmbedVec M_toep) k) *
      (posDFTMatrix (2 * n) *ᵥ zeroPadFin n x) k) =
      (2 * (n : ℂ))⁻¹ • (fun k ↦
        (Real.sqrt (2 * n) : ℂ) *
          (posDFTMatrix (2 * n) *ᵥ circulantEmbedVec M_toep) k *
        (posDFTMatrix (2 * n) *ᵥ zeroPadFin n x) k) := by
    ext k
    rw [inv_sqrt_two_mul_eq_inv_mul_sqrt n hn, Pi.smul_apply, smul_eq_mul]
    ring
  have hmul : headFin n ((posDFTMatrix (2 * n))ᴴ *ᵥ (fun k ↦
      ((Real.sqrt (2 * n) : ℂ)⁻¹ *
        (posDFTMatrix (2 * n) *ᵥ circulantEmbedVec M_toep) k) *
      (posDFTMatrix (2 * n) *ᵥ zeroPadFin n x) k)) ⟨0, hn⟩ = (1 / 2 : ℂ) := by
    rw [hvec, mulVec_smul, headFin_smul, Pi.smul_apply, smul_eq_mul,
      ← hT.mulVec_eq_headFin_posDFTMatrix x, hsum]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  exact ⟨hT, hmul, hsum, half_ne_natCast hn⟩

/-- Counterexample showing for every `n ≥ 1` that scaling by `(Real.sqrt (2 * n))⁻¹` instead of
`Real.sqrt (2 * n)` in the unitary `2n`-point DFT adjoint Toeplitz matvec formula fails: taking
`M_toep = Matrix.of (fun _ _ ↦ 1)` and `x = fun _ ↦ 1` under `unitaryDFT1D (2 * n)`, the
conjugated `(2n)^{-1/2}` expression yields `1 / 2 ≠ n = (M_toepᴴ *ᵥ x) 0`. -/
theorem toeplitz_conjTranspose_inv_sqrt_unitaryDFT1D_ne_mulVec (n : ℕ) (hn : 0 < n) :
    let M_toep : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
    let x : Fin n → ℂ := fun _ ↦ 1
    M_toep.IsToeplitz ∧
      headFin n ((unitaryDFT1D (2 * n))ᴴ *ᵥ (fun k ↦
        star ((Real.sqrt (2 * n) : ℂ)⁻¹ *
          (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec M_toep) k) *
        (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k)) ⟨0, hn⟩ = (1 / 2 : ℂ) ∧
      (M_toepᴴ *ᵥ x) ⟨0, hn⟩ = (n : ℂ) ∧
      (1 / 2 : ℂ) ≠ (n : ℂ) := by
  dsimp only
  let M_toep : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
  let x : Fin n → ℂ := fun _ ↦ 1
  have hT : M_toep.IsToeplitz := fun _ _ _ _ _ ↦ rfl
  have hsum : (M_toepᴴ *ᵥ x) ⟨0, hn⟩ = (n : ℂ) := by
    simp [M_toep, x, Matrix.mulVec, dotProduct]
  have hstar : star ((2 * (n : ℂ))⁻¹) = (2 * (n : ℂ))⁻¹ := by
    simp
  have hvec : (fun k : Fin (2 * n) ↦
      star ((Real.sqrt (2 * n) : ℂ)⁻¹ *
        (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec M_toep) k) *
      (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k) =
      (2 * (n : ℂ))⁻¹ • (fun k ↦
        star ((Real.sqrt (2 * n) : ℂ) *
          (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec M_toep) k) *
        (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k) := by
    ext k
    rw [inv_sqrt_two_mul_eq_inv_mul_sqrt n hn, mul_assoc, star_mul', hstar, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hmul : headFin n ((unitaryDFT1D (2 * n))ᴴ *ᵥ (fun k ↦
      star ((Real.sqrt (2 * n) : ℂ)⁻¹ *
        (unitaryDFT1D (2 * n) *ᵥ circulantEmbedVec M_toep) k) *
      (unitaryDFT1D (2 * n) *ᵥ zeroPadFin n x) k)) ⟨0, hn⟩ = (1 / 2 : ℂ) := by
    rw [hvec, mulVec_smul, headFin_smul, Pi.smul_apply, smul_eq_mul,
      ← hT.conjTranspose_mulVec_eq_headFin_unitaryDFT1D x, hsum]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  exact ⟨hT, hmul, hsum, half_ne_natCast hn⟩

/-- Positive `Fin 2` rectangular (`Fin 2 × Fin 3`) witness verifying non-triviality, lower
block-triangularity, block Toeplitz structure, SOTI Toeplitz blocks, and exact forward/adjoint
FFT matvecs. -/
theorem p2oFFT_fin2_rect_witness :
    let K : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ := fun t ↦
      if t.1 = 0 then Matrix.of fun i j ↦ ((i.1 + 1 : ℕ) : ℂ) + ((j.1 : ℕ) : ℂ) * Complex.I
      else Matrix.of fun i j ↦ ((2 * i.1 + j.1 + 1 : ℕ) : ℂ)
    let F := blockLowerToeplitz K
    let m : Fin 2 × Fin 3 → ℂ := fun p ↦ ((p.1.1 + 1 : ℕ) : ℂ) + ((p.2.1 : ℕ) : ℂ)
    let d : Fin 2 × Fin 2 → ℂ := fun p ↦ ((p.1.1 + 2 * p.2.1 + 1 : ℕ) : ℂ)
    F ≠ 0 ∧
      F.IsBlockLowerTriangular ∧
      F.IsBlockToeplitz ∧
      (∀ a b, (sotiKernelBlock K a b).IsToeplitz) ∧
      p2oFFTForwardVec 2 (p2oBlockSpectrum K) m = F *ᵥ m ∧
      p2oFFTAdjointVec 2 (p2oBlockSpectrum K) d = Fᴴ *ᵥ d ∧
      F *ᵥ m ≠ 0 ∧
      Fᴴ *ᵥ d ≠ 0 := by
  dsimp only
  let K : Fin 2 → Matrix (Fin 2) (Fin 3) ℂ := fun t ↦
    if t.1 = 0 then Matrix.of fun i j ↦ ((i.1 + 1 : ℕ) : ℂ) + ((j.1 : ℕ) : ℂ) * Complex.I
    else Matrix.of fun i j ↦ ((2 * i.1 + j.1 + 1 : ℕ) : ℂ)
  let F := blockLowerToeplitz K
  let m : Fin 2 × Fin 3 → ℂ := fun p ↦ ((p.1.1 + 1 : ℕ) : ℂ) + ((p.2.1 : ℕ) : ℂ)
  let d : Fin 2 × Fin 2 → ℂ := fun p ↦ ((p.1.1 + 2 * p.2.1 + 1 : ℕ) : ℂ)
  have hF0 : F ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 (0, 0)) (0, 0)
    simp [F, K, blockLowerToeplitz_apply] at h
  have hFm0 : F *ᵥ m ≠ 0 := by
    intro h0
    have h := congrFun h0 (0, 0)
    simp only [F, K, m, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, blockLowerToeplitz_apply, Pi.zero_apply] at h
    norm_num [Complex.ext_iff] at h
  have hFd0 : Fᴴ *ᵥ d ≠ 0 := by
    intro h0
    have h := congrFun h0 (0, 0)
    simp only [F, K, d, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, blockLowerToeplitz_apply, Pi.zero_apply] at h
    norm_num [Complex.ext_iff] at h
  exact ⟨hF0, isBlockLowerTriangular_blockLowerToeplitz K, isBlockToeplitz_blockLowerToeplitz K,
    isToeplitz_sotiKernelBlock K, p2oFFTForwardVec_eq_mulVec K m,
    p2oFFTAdjointVec_eq_conjTranspose_mulVec K d, hFm0, hFd0⟩

end ErrataAndWitnesses

end Papers.arxiv_2407_13066
