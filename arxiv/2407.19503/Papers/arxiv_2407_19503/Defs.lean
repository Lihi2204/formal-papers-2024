module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-Gen Xia, Wei Wang, "Discrete Spectrum
   Analysis of Vector OFDM Signals", arXiv:2407.19503 (v2), https://arxiv.org/abs/2407.19503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant

/-!
# Discrete VOFDM Signals, Spectrum Vectors, and Partitioned Precoding Matrices

This module formalizes the discrete signal, discrete spectrum, twiddle modulation, and block-matrix
definitions from Section II of Xiang-Gen Xia and Wei Wang, *Discrete Spectrum Analysis of Vector
OFDM Signals* (`arXiv:2407.19503v2`), proved under standard Lean axioms.

Given vector size `M` and IFFT size `N`, an array of information symbol vectors
`x : Fin N → Fin M → ℂ` (eq. (0)) is transformed component-wise along the subcarrier index `k`
by the normalized `N`-point inverse discrete Fourier transform `Matrix.posDFTMatrix N` (eq. (1))
into time-domain vector blocks `X_n` (eq. (2)), concatenated into the length-`M * N` discrete
VOFDM signal `X` (eq. (3)), and analyzed via the normalized `(M * N)`-point discrete Fourier
transform `Matrix.dftMatrix (M * N)` (eq. (4)) to extract the evenly distributed spectrum vectors
`y_k` of length `M` (eq. (5)). We also define the `W_{MN}^{nk}`-modulated symbol vectors and the
column-partitioned submatrices of `W_M` and `I_M` appearing in the local precoding system (7)–(10).

## Main declarations

* `Papers.«arxiv-2407.19503».dftRoot`: primitive-phase exponential `W_K = exp(-2πi / K)`.
* `Papers.«arxiv-2407.19503».vofdmTimeBlock`: time-domain block `X_n(m)` via `N`-point IFFT.
* `Papers.«arxiv-2407.19503».vofdmSignal`: concatenated length-`(M * N)` VOFDM signal `X`.
* `Papers.«arxiv-2407.19503».vofdmSpectrum`: `(M * N)`-point FFT `y = FFT_{MN}(X)`.
* `Papers.«arxiv-2407.19503».vofdmSpectrumVec`: `k`-th evenly distributed spectrum vector `y_k`.
* `Papers.«arxiv-2407.19503».modulatedVec`: twiddle-modulated vector `x̂_k(n) = x_k(n) W_{MN}^{nk}`.
* `Papers.«arxiv-2407.19503».demodulatedVec`: inverse twiddle demodulation multiplying by
  `(W_{MN}^{nk})⁻¹`.
* `Papers.«arxiv-2407.19503».dftBlockLeft`, `Papers.«arxiv-2407.19503».dftBlockRight`: column
  blocks `W_{M,1}` and `W_{M,2}` of `Matrix.dftMatrix (M₁ + M₂)`.
* `Papers.«arxiv-2407.19503».idBlockLeft`, `Papers.«arxiv-2407.19503».idBlockRight`: column blocks
  `I_{M,1}` and `I_{M,2}` of `(1 : Matrix (Fin (M₁ + M₂)) (Fin (M₁ + M₂)) ℂ)`.
* `Papers.«arxiv-2407.19503».precodingLHS`, `Papers.«arxiv-2407.19503».precodingRHS`: block
  matrices `(I_{M,1}, -W_{M,2})` and `(W_{M,1}, -I_{M,2})` in the linear precoding system.

## Source correspondence

* `paper_1c.tex`, Section II, equations `(0)`–`(5)`, `W_K` definition
  on line 219, and equations `(7)`–`(10)` (`arXiv:2407.19503v2`).
-/

public section

namespace Papers.arxiv_2407_19503

open Matrix Complex

/-! ### Section 1: Fundamental Exponential `W_K` and Index Arithmetic -/

/-- For a natural number `K`, `dftRoot K` is the complex exponential `W_K = exp(-2πi / K)`. -/
@[nolint defsWithUnderscore]
noncomputable def dftRoot (K : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (K : ℂ))

theorem dftRoot_def (K : ℕ) :
    dftRoot K = Complex.exp (-2 * Real.pi * Complex.I / (K : ℂ)) := by rfl

@[simp, grind =]
theorem dftRoot_apply (K : ℕ) :
    dftRoot K = Complex.exp (-2 * Real.pi * Complex.I / (K : ℂ)) := by rfl

/-- Integer powers of `dftRoot K` evaluate to `exp(-2πi · z / K)`. -/
theorem dftRoot_zpow (K : ℕ) (z : ℤ) :
    dftRoot K ^ z = Complex.exp (-2 * Real.pi * Complex.I * (z : ℂ) / (K : ℂ)) := by
  rw [dftRoot_def, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Natural-number powers of `dftRoot K` evaluate to `exp(-2πi · a / K)`. -/
theorem dftRoot_pow (K a : ℕ) :
    dftRoot K ^ a = Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) / (K : ℂ)) := by
  rw [dftRoot_def, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Every power of `dftRoot K` is nonzero. -/
theorem dftRoot_pow_ne_zero (K a : ℕ) : dftRoot K ^ a ≠ 0 :=
  pow_ne_zero a (Complex.exp_ne_zero _)

/-- Entries of the canonical `K`-point DFT matrix `Matrix.dftMatrix K` expressed via `dftRoot K`. -/
theorem dftMatrix_eq_inv_sqrt_mul_dftRoot_pow (K : ℕ) (m n : Fin K) :
    dftMatrix K m n = ((Real.sqrt K : ℂ)⁻¹) * dftRoot K ^ (m.1 * n.1) := by
  rw [dftMatrix_apply, dftRoot_pow]
  congr 2
  push_cast
  ring

/-- Entries of the canonical `N`-point IFFT matrix `Matrix.posDFTMatrix N` expressed via inverse
powers `(dftRoot N ^ (n * k))⁻¹ = exp(2πi · n · k / N)`. -/
theorem posDFTMatrix_eq_inv_sqrt_mul_inv_dftRoot_pow (N : ℕ) (n k : Fin N) :
    posDFTMatrix N n k = ((Real.sqrt N : ℂ)⁻¹) * (dftRoot N ^ (n.1 * k.1))⁻¹ := by
  rw [posDFTMatrix_apply, dftRoot_pow, ← Complex.exp_neg]
  congr 2
  push_cast
  ring

/-- Time-domain flatten index `n * M + m < M * N` corresponding to time-block concatenation
`X = (X_0^T, X_1^T, ..., X_{N-1}^T)^T`, where `X_n` has length `M` (`0 ≤ n < N`, `0 ≤ m < M`). -/
@[nolint defsWithUnderscore]
def timeFlatIndex {M N : ℕ} (n : Fin N) (m : Fin M) : Fin (M * N) :=
  ⟨n.1 * M + m.1, by
    calc n.1 * M + m.1 < n.1 * M + M := Nat.add_lt_add_left m.2 (n.1 * M)
      _ = (n.1 + 1) * M := by ring
      _ ≤ N * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt n.2)
      _ = M * N := Nat.mul_comm N M⟩

@[simp, grind =]
theorem val_timeFlatIndex {M N : ℕ} (n : Fin N) (m : Fin M) :
    (timeFlatIndex n m).1 = n.1 * M + m.1 := by rfl

/-- Equivalence `(n, m) ↦ n * M + m` between `Fin N × Fin M` and `Fin (M * N)` for time-domain
block concatenation. -/
@[nolint defsWithUnderscore]
def timeFlatEquiv (M N : ℕ) : Fin N × Fin M ≃ Fin (M * N) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm N M))

@[simp, grind =]
theorem timeFlatEquiv_apply {M N : ℕ} (p : Fin N × Fin M) :
    timeFlatEquiv M N p = timeFlatIndex p.1 p.2 := by
  ext
  simp [timeFlatEquiv, finProdFinEquiv]
  ring

@[simp]
theorem timeFlatEquiv_symm_timeFlatIndex {M N : ℕ} (n : Fin N) (m : Fin M) :
    (timeFlatEquiv M N).symm (timeFlatIndex n m) = (n, m) := by
  simpa using (timeFlatEquiv M N).symm_apply_apply (n, m)

/-- Frequency-domain index `m * N + k < M * N` locating component `y_k(m)` inside the length-`M * N`
spectrum vector `y = (y_0(0), ..., y_{N-1}(0), ..., y_0(M-1), ..., y_{N-1}(M-1))^T`. -/
@[nolint defsWithUnderscore]
def freqFlatIndex {M N : ℕ} (m : Fin M) (k : Fin N) : Fin (M * N) :=
  finProdFinEquiv (m, k)

@[simp, grind =]
theorem val_freqFlatIndex {M N : ℕ} (m : Fin M) (k : Fin N) :
    (freqFlatIndex m k).1 = m.1 * N + k.1 := by
  simp [freqFlatIndex, finProdFinEquiv]
  ring

/-! ### Section 2: Discrete VOFDM Signal and Spectrum Definitions -/

/-- Component-wise `N`-point IFFT along the index `k` direction: for information symbol vectors
`x : Fin N → Fin M → ℂ` and `0 ≤ n < N`, `X_n(m) = (IFFT_N (x_0(m), ..., x_{N-1}(m)))_n`. -/
@[nolint defsWithUnderscore]
noncomputable def vofdmTimeBlock {M N : ℕ} (x : Fin N → Fin M → ℂ) (n : Fin N) : Fin M → ℂ :=
  fun m ↦ (posDFTMatrix N *ᵥ fun k ↦ x k m) n

theorem vofdmTimeBlock_def {M N : ℕ} (x : Fin N → Fin M → ℂ) (n : Fin N) :
    vofdmTimeBlock x n = fun m ↦ (posDFTMatrix N *ᵥ fun k ↦ x k m) n := by rfl

@[simp, grind =]
theorem vofdmTimeBlock_apply {M N : ℕ} (x : Fin N → Fin M → ℂ) (n : Fin N) (m : Fin M) :
    vofdmTimeBlock x n m = ∑ k : Fin N, posDFTMatrix N n k * x k m := by
  simp [vofdmTimeBlock, Matrix.mulVec, dotProduct]

/-- The discrete VOFDM signal `X : Fin (M * N) → ℂ` before cyclic-prefix insertion, formed by
concatenating `(X_0^T, X_1^T, ..., X_{N-1}^T)^T`. -/
@[nolint defsWithUnderscore]
noncomputable def vofdmSignal {M N : ℕ} (x : Fin N → Fin M → ℂ) : Fin (M * N) → ℂ :=
  fun idx ↦
    let p := (timeFlatEquiv M N).symm idx
    vofdmTimeBlock x p.1 p.2

theorem vofdmSignal_def {M N : ℕ} (x : Fin N → Fin M → ℂ) :
    vofdmSignal x = fun idx ↦
      let p := (timeFlatEquiv M N).symm idx
      vofdmTimeBlock x p.1 p.2 := by rfl

@[simp, grind =]
theorem vofdmSignal_timeFlatIndex {M N : ℕ} (x : Fin N → Fin M → ℂ) (n : Fin N) (m : Fin M) :
    vofdmSignal x (timeFlatIndex n m) = vofdmTimeBlock x n m := by
  simp [vofdmSignal]

/-- The `(M * N)`-point discrete spectrum `y = FFT_{MN}(X)` of the discrete VOFDM signal `X`. -/
@[nolint defsWithUnderscore]
noncomputable def vofdmSpectrum {M N : ℕ} (x : Fin N → Fin M → ℂ) : Fin (M * N) → ℂ :=
  dftMatrix (M * N) *ᵥ vofdmSignal x

theorem vofdmSpectrum_def {M N : ℕ} (x : Fin N → Fin M → ℂ) :
    vofdmSpectrum x = dftMatrix (M * N) *ᵥ vofdmSignal x := by rfl

@[simp, grind =]
theorem vofdmSpectrum_apply {M N : ℕ} (x : Fin N → Fin M → ℂ) (r : Fin (M * N)) :
    vofdmSpectrum x r = ∑ idx : Fin (M * N), dftMatrix (M * N) r idx * vofdmSignal x idx := by
  simp [vofdmSpectrum, Matrix.mulVec, dotProduct]

/-- The `k`-th discrete spectrum vector `y_k = (y_k(0), y_k(1), ..., y_k(M-1))^T` of length `M`,
whose components `y_k(m) = y(m * N + k)` are evenly distributed with stride `N` across
`vofdmSpectrum x`. -/
@[nolint defsWithUnderscore]
noncomputable def vofdmSpectrumVec {M N : ℕ} (x : Fin N → Fin M → ℂ) (k : Fin N) : Fin M → ℂ :=
  fun m ↦ vofdmSpectrum x (freqFlatIndex m k)

theorem vofdmSpectrumVec_def {M N : ℕ} (x : Fin N → Fin M → ℂ) (k : Fin N) :
    vofdmSpectrumVec x k = fun m ↦ vofdmSpectrum x (freqFlatIndex m k) := by rfl

@[simp, grind =]
theorem vofdmSpectrumVec_apply {M N : ℕ} (x : Fin N → Fin M → ℂ) (k : Fin N) (m : Fin M) :
    vofdmSpectrumVec x k m = vofdmSpectrum x (freqFlatIndex m k) := by rfl

/-! ### Section 3: Twiddle Modulation and Partitioned Precoding Matrices -/

/-- Twiddle-modulated symbol vector `x̂_k(n) = x_k(n) W_{MN}^{nk}` (`0 ≤ n < M`, `0 ≤ k < N`). -/
@[nolint defsWithUnderscore]
noncomputable def modulatedVec {M N : ℕ} (k : Fin N) (xk : Fin M → ℂ) : Fin M → ℂ :=
  fun n ↦ xk n * dftRoot (M * N) ^ (n.1 * k.1)

theorem modulatedVec_def {M N : ℕ} (k : Fin N) (xk : Fin M → ℂ) :
    modulatedVec k xk = fun n ↦ xk n * dftRoot (M * N) ^ (n.1 * k.1) := by rfl

@[simp, grind =]
theorem modulatedVec_apply {M N : ℕ} (k : Fin N) (xk : Fin M → ℂ) (n : Fin M) :
    modulatedVec k xk n = xk n * dftRoot (M * N) ^ (n.1 * k.1) := by rfl

@[simp]
theorem modulatedVec_zero {M N : ℕ} (k : Fin N) :
    modulatedVec k (0 : Fin M → ℂ) = 0 := by
  ext n
  simp

/-- Inverse twiddle demodulation recovering `x_k(n) = x̂_k(n) (W_{MN}^{nk})⁻¹` from `x̂_k`. -/
@[nolint defsWithUnderscore]
noncomputable def demodulatedVec {M N : ℕ} (k : Fin N) (xHat : Fin M → ℂ) : Fin M → ℂ :=
  fun n ↦ xHat n * (dftRoot (M * N) ^ (n.1 * k.1))⁻¹

theorem demodulatedVec_def {M N : ℕ} (k : Fin N) (xHat : Fin M → ℂ) :
    demodulatedVec k xHat = fun n ↦ xHat n * (dftRoot (M * N) ^ (n.1 * k.1))⁻¹ := by rfl

@[simp, grind =]
theorem demodulatedVec_apply {M N : ℕ} (k : Fin N) (xHat : Fin M → ℂ) (n : Fin M) :
    demodulatedVec k xHat n = xHat n * (dftRoot (M * N) ^ (n.1 * k.1))⁻¹ := by rfl

@[simp]
theorem modulatedVec_demodulatedVec {M N : ℕ} (k : Fin N) (xHat : Fin M → ℂ) :
    modulatedVec k (demodulatedVec k xHat) = xHat := by
  ext n
  rw [modulatedVec_apply, demodulatedVec_apply, mul_assoc,
    inv_mul_cancel₀ (dftRoot_pow_ne_zero (M * N) (n.1 * k.1)), mul_one]

@[simp]
theorem demodulatedVec_modulatedVec {M N : ℕ} (k : Fin N) (xk : Fin M → ℂ) :
    demodulatedVec k (modulatedVec k xk) = xk := by
  ext n
  rw [demodulatedVec_apply, modulatedVec_apply, mul_assoc,
    mul_inv_cancel₀ (dftRoot_pow_ne_zero (M * N) (n.1 * k.1)), mul_one]

/-- First `M₁` columns `W_{M,1}` of the `(M₁ + M₂)`-point DFT matrix `W_{M₁ + M₂}`. -/
@[nolint defsWithUnderscore]
noncomputable def dftBlockLeft (M₁ M₂ : ℕ) : Matrix (Fin (M₁ + M₂)) (Fin M₁) ℂ :=
  (dftMatrix (M₁ + M₂)).submatrix id (Fin.castAdd M₂)

theorem dftBlockLeft_def (M₁ M₂ : ℕ) :
    dftBlockLeft M₁ M₂ = (dftMatrix (M₁ + M₂)).submatrix id (Fin.castAdd M₂) := by rfl

@[simp, grind =]
theorem dftBlockLeft_apply (M₁ M₂ : ℕ) (i : Fin (M₁ + M₂)) (j : Fin M₁) :
    dftBlockLeft M₁ M₂ i j = dftMatrix (M₁ + M₂) i (Fin.castAdd M₂ j) := by rfl

/-- Last `M₂` columns `W_{M,2}` of the `(M₁ + M₂)`-point DFT matrix `W_{M₁ + M₂}`. -/
@[nolint defsWithUnderscore]
noncomputable def dftBlockRight (M₁ M₂ : ℕ) : Matrix (Fin (M₁ + M₂)) (Fin M₂) ℂ :=
  (dftMatrix (M₁ + M₂)).submatrix id (Fin.natAdd M₁)

theorem dftBlockRight_def (M₁ M₂ : ℕ) :
    dftBlockRight M₁ M₂ = (dftMatrix (M₁ + M₂)).submatrix id (Fin.natAdd M₁) := by rfl

@[simp, grind =]
theorem dftBlockRight_apply (M₁ M₂ : ℕ) (i : Fin (M₁ + M₂)) (j : Fin M₂) :
    dftBlockRight M₁ M₂ i j = dftMatrix (M₁ + M₂) i (Fin.natAdd M₁ j) := by rfl

/-- First `M₁` columns `I_{M,1}` of the `(M₁ + M₂) × (M₁ + M₂)` identity matrix. -/
@[nolint defsWithUnderscore]
def idBlockLeft (M₁ M₂ : ℕ) : Matrix (Fin (M₁ + M₂)) (Fin M₁) ℂ :=
  (1 : Matrix (Fin (M₁ + M₂)) (Fin (M₁ + M₂)) ℂ).submatrix id (Fin.castAdd M₂)

theorem idBlockLeft_def (M₁ M₂ : ℕ) :
    idBlockLeft M₁ M₂ =
      (1 : Matrix (Fin (M₁ + M₂)) (Fin (M₁ + M₂)) ℂ).submatrix id (Fin.castAdd M₂) := by rfl

@[simp, grind =]
theorem idBlockLeft_apply (M₁ M₂ : ℕ) (i : Fin (M₁ + M₂)) (j : Fin M₁) :
    idBlockLeft M₁ M₂ i j =
      (1 : Matrix (Fin (M₁ + M₂)) (Fin (M₁ + M₂)) ℂ) i (Fin.castAdd M₂ j) := by rfl

/-- Last `M₂` columns `I_{M,2}` of the `(M₁ + M₂) × (M₁ + M₂)` identity matrix. -/
@[nolint defsWithUnderscore]
def idBlockRight (M₁ M₂ : ℕ) : Matrix (Fin (M₁ + M₂)) (Fin M₂) ℂ :=
  (1 : Matrix (Fin (M₁ + M₂)) (Fin (M₁ + M₂)) ℂ).submatrix id (Fin.natAdd M₁)

theorem idBlockRight_def (M₁ M₂ : ℕ) :
    idBlockRight M₁ M₂ =
      (1 : Matrix (Fin (M₁ + M₂)) (Fin (M₁ + M₂)) ℂ).submatrix id (Fin.natAdd M₁) := by rfl

@[simp, grind =]
theorem idBlockRight_apply (M₁ M₂ : ℕ) (i : Fin (M₁ + M₂)) (j : Fin M₂) :
    idBlockRight M₁ M₂ i j =
      (1 : Matrix (Fin (M₁ + M₂)) (Fin (M₁ + M₂)) ℂ) i (Fin.natAdd M₁ j) := by rfl

/-- Left-hand side block matrix `(I_{M,1}, -W_{M,2})` of the linear precoding system, indexed on
columns `Fin M₁ ⊕ Fin M₂`. -/
@[nolint defsWithUnderscore]
noncomputable def precodingLHS (M₁ M₂ : ℕ) : Matrix (Fin (M₁ + M₂)) (Fin M₁ ⊕ Fin M₂) ℂ :=
  Matrix.fromCols (idBlockLeft M₁ M₂) (-dftBlockRight M₁ M₂)

theorem precodingLHS_def (M₁ M₂ : ℕ) :
    precodingLHS M₁ M₂ = Matrix.fromCols (idBlockLeft M₁ M₂) (-dftBlockRight M₁ M₂) := by rfl

@[simp, grind =]
theorem precodingLHS_apply_inl (M₁ M₂ : ℕ) (i : Fin (M₁ + M₂)) (j : Fin M₁) :
    precodingLHS M₁ M₂ i (Sum.inl j) = idBlockLeft M₁ M₂ i j := by rfl

@[simp, grind =]
theorem precodingLHS_apply_inr (M₁ M₂ : ℕ) (i : Fin (M₁ + M₂)) (j : Fin M₂) :
    precodingLHS M₁ M₂ i (Sum.inr j) = -dftBlockRight M₁ M₂ i j := by rfl

/-- Right-hand side block matrix `(W_{M,1}, -I_{M,2})` of the linear precoding system, indexed on
columns `Fin M₁ ⊕ Fin M₂`. -/
@[nolint defsWithUnderscore]
noncomputable def precodingRHS (M₁ M₂ : ℕ) : Matrix (Fin (M₁ + M₂)) (Fin M₁ ⊕ Fin M₂) ℂ :=
  Matrix.fromCols (dftBlockLeft M₁ M₂) (-idBlockRight M₁ M₂)

theorem precodingRHS_def (M₁ M₂ : ℕ) :
    precodingRHS M₁ M₂ = Matrix.fromCols (dftBlockLeft M₁ M₂) (-idBlockRight M₁ M₂) := by rfl

@[simp, grind =]
theorem precodingRHS_apply_inl (M₁ M₂ : ℕ) (i : Fin (M₁ + M₂)) (j : Fin M₁) :
    precodingRHS M₁ M₂ i (Sum.inl j) = dftBlockLeft M₁ M₂ i j := by rfl

@[simp, grind =]
theorem precodingRHS_apply_inr (M₁ M₂ : ℕ) (i : Fin (M₁ + M₂)) (j : Fin M₂) :
    precodingRHS M₁ M₂ i (Sum.inr j) = -idBlockRight M₁ M₂ i j := by rfl

end Papers.arxiv_2407_19503
