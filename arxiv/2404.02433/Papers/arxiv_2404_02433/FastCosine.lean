module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Ye, Shubin Fu, Eric T. Chung, "A
   fast cosine transformation accelerated method for predicting effective thermal conductivity",
   arXiv:2404.02433, https://arxiv.org/abs/2404.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Papers.arxiv_2404_02433.CosineSolver

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fast Cosine Transforms via Discrete Fourier Transforms

One- and two-dimensional Discrete Fourier Transforms (DFT) bridged to `Matrix.dftMatrix`,
Makhoul even-odd spatial permutations (`fctPre2D`, `iFctPost2D`), three-phase 2D forward and
backward Fast Cosine Transforms (`fct2D`, `iFct2D`) proved identically equal to `forwardDCT2D`
and `backwardDCT2D` under standard Lean axioms, realness of the intermediate inverse-DFT array,
conjugate symmetry of the frequency-domain arrays, and exactness of the FCT-accelerated
preconditioner solver `solveRefPreconditionerFCT`.

## Main declarations
* `forwardDFT1D`, `backwardDFT1D`, `forwardDFT2D`, `backwardDFT2D`: 1D and 2D DFTs, bridges to
  `Matrix.dftMatrix`, iterated 1D factorizations, and exact inversion identities.
* `fctPreIndex1D`, `iFctPostIndex1D`, `fctPrePerm1D`, `fctPre2D`, `iFctPost2D`: 1D and 2D Makhoul
  reorderings, 4-quadrant piecewise formulas, and mutual inversion for all grid sizes.
* `fctPost2D`, `fct2D`, `fct2D_eq_forwardDCT2D`: three-phase forward 2D FCT and exact equality
  with `forwardDCT2D`.
* `iFctPre2D`, `im_backwardDFT2D_iFctPre2D_eq_zero`, `iFct2D`, `iFct2D_eq_backwardDCT2D`:
  three-phase backward 2D iFCT, realness of the intermediate iDFT output, and exact equality
  with `backwardDCT2D`.
* `dftNegIndex`, `forwardDFT2D_ofReal_conjSymm`, `fct_wHat_conjSymm`, `iFctPre2D_conjSymm`,
  `fct2DSlices`, `iFct2DSlices`, `solveRefPreconditionerFCT`, `solveRefPreconditionerFCT_spec`:
  Hermitian conjugate symmetry and exactness of the FCT preconditioner solver.

## Source correspondence & errata
* `main-text.tex` (`arXiv:2404.02433`, Section 3.3, lines 585–654):
  2D DFT/iDFT (lines 593–594), `\label{eq:FCT}` (lines 598–621), `\label{eq:iFCT}` (lines
  623–649), `\label{eq:conjugate sym}` (lines 650–653, with periodic DFT modular reflection
  `dftNegIndex` across all modes and literal `Nx - i'` for `i' ≠ 0`), and `\label{alg:solve ref}`
  via FCTs.
* Minor notation notes (see `README.md#formalization-notes`):
  (1) Line 594 writes summand `\hat{w}_{i,j}` inside `\sum_{i',j'}` instead of `\hat{w}_{i',j'}`;
  `backwardDFT2D` uses `wHat i' j'`.
  (2) Lines 632–633 write `-\mathrm{i}\hat{w}_{0,N^y-j'}` and `-\mathrm{i}\hat{w}_{N^x-i',0}` on
  the right-hand side of `iFCT-Pre` instead of `-\mathrm{i}\hat{v}_{0,N^y-j'}` and
  `-\mathrm{i}\hat{v}_{N^x-i',0}`; `iFctPre2D` uses `vHat`.
-/
public section
namespace Papers.arxiv_2404_02433
open Matrix

/-! ### 1. One- and Two-Dimensional Discrete Fourier Transforms -/

/-- Forward 1D Discrete Fourier Transform mapping `u : Fin N → ℂ` to `\hat{u} : Fin N → ℂ`. -/
noncomputable def forwardDFT1D {N : ℕ} (u : Fin N → ℂ) (i' : Fin N) : ℂ :=
  ∑ i : Fin N, u i * Complex.exp (-2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ)))
theorem forwardDFT1D_def {N : ℕ} (u : Fin N → ℂ) : forwardDFT1D u = fun i' ↦ ∑ i : Fin N,
    u i * Complex.exp (-2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ))) := by rfl
@[simp, grind =] theorem forwardDFT1D_apply {N : ℕ} (u : Fin N → ℂ) (i' : Fin N) :
    forwardDFT1D u i' = ∑ i : Fin N,
      u i * Complex.exp (-2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ))) := by rfl

/-- Backward 1D Discrete Fourier Transform mapping `\hat{u} : Fin N → ℂ` to `u : Fin N → ℂ`. -/
noncomputable def backwardDFT1D {N : ℕ} (uHat : Fin N → ℂ) (i : Fin N) : ℂ :=
  (1 / (N : ℂ)) * ∑ i' : Fin N,
    uHat i' * Complex.exp (2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ)))
theorem backwardDFT1D_def {N : ℕ} (uHat : Fin N → ℂ) : backwardDFT1D uHat = fun i ↦
    (1 / (N : ℂ)) * ∑ i' : Fin N,
      uHat i' * Complex.exp (2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ))) := by rfl
@[simp, grind =] theorem backwardDFT1D_apply {N : ℕ} (uHat : Fin N → ℂ) (i : Fin N) :
    backwardDFT1D uHat i = (1 / (N : ℂ)) * ∑ i' : Fin N,
      uHat i' * Complex.exp (2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ))) := by rfl

private lemma sqrt_natCast_ne_zero {N : ℕ} [NeZero N] : (Real.sqrt N : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'

/-- `forwardDFT1D` equals `(√N) • (Matrix.dftMatrix N *ᵥ u)`. -/
theorem forwardDFT1D_eq_dftMatrix_mulVec {N : ℕ} (u : Fin N → ℂ) (i' : Fin N) :
    forwardDFT1D u i' = (Real.sqrt N : ℂ) * (Matrix.dftMatrix N *ᵥ u) i' := by
  have : NeZero N := ⟨(Nat.zero_lt_of_lt i'.isLt).ne'⟩
  rw [forwardDFT1D_apply, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set E : ℂ := Complex.exp (-2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ)))
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * (i'.1 : ℂ) * (i.1 : ℂ) / (N : ℂ)) = E := by
    dsimp [E]; congr 1; ring
  rw [Matrix.dftMatrix_apply, hexp,
    show (Real.sqrt N : ℂ) * (((Real.sqrt N : ℂ)⁻¹ * E) * u i) =
      ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)⁻¹) * (u i * E) by ring,
    mul_inv_cancel₀ sqrt_natCast_ne_zero, one_mul]

/-- `backwardDFT1D` equals `(√N)⁻¹ • ((Matrix.dftMatrix N)ᴴ *ᵥ uHat)`. -/
theorem backwardDFT1D_eq_dftMatrix_conjTranspose_mulVec {N : ℕ}
    (uHat : Fin N → ℂ) (i : Fin N) :
    backwardDFT1D uHat i = ((Real.sqrt N : ℂ)⁻¹) * ((Matrix.dftMatrix N)ᴴ *ᵥ uHat) i := by
  have hsqrt_sq : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = 1 / (N : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast, one_div]
  rw [backwardDFT1D_apply, mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, Matrix.dftMatrix_apply, RCLike.star_def, map_mul,
    map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  rw [show starRingEnd ℂ (-2 * Real.pi * Complex.I * (i'.1 : ℂ) * (i.1 : ℂ) / (N : ℂ)) =
      2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ)) by
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring]
  linear_combination
    -uHat i' * Complex.exp (2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ))) *
      hsqrt_sq

private lemma dftMatrix_mul_conjTranspose (N : ℕ) [NeZero N] :
    Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup N)

/-- Left inverse identity `backwardDFT1D (forwardDFT1D u) = u` when `N > 0`. -/
@[simp] theorem backwardDFT1D_forwardDFT1D {N : ℕ} [NeZero N] (u : Fin N → ℂ) :
    backwardDFT1D (forwardDFT1D u) = u := by
  ext i; rw [backwardDFT1D_eq_dftMatrix_conjTranspose_mulVec,
    show forwardDFT1D u = (Real.sqrt N : ℂ) • (Matrix.dftMatrix N *ᵥ u) from
      funext (forwardDFT1D_eq_dftMatrix_mulVec u),
    mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ sqrt_natCast_ne_zero,
    one_mul, mulVec_mulVec, Matrix.dftMatrix_conjTranspose_mul_self, one_mulVec]

/-- Right inverse identity `forwardDFT1D (backwardDFT1D uHat) = uHat` when `N > 0`. -/
@[simp] theorem forwardDFT1D_backwardDFT1D {N : ℕ} [NeZero N] (uHat : Fin N → ℂ) :
    forwardDFT1D (backwardDFT1D uHat) = uHat := by
  ext i'; rw [forwardDFT1D_eq_dftMatrix_mulVec,
    show backwardDFT1D uHat = ((Real.sqrt N : ℂ)⁻¹) • ((Matrix.dftMatrix N)ᴴ *ᵥ uHat) from
      funext (backwardDFT1D_eq_dftMatrix_conjTranspose_mulVec uHat),
    mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ sqrt_natCast_ne_zero,
    one_mul, mulVec_mulVec, dftMatrix_mul_conjTranspose, one_mulVec]

/-- Forward 2D Discrete Fourier Transform on `Fin Nx → Fin Ny → ℂ`. -/
noncomputable def forwardDFT2D {Nx Ny : ℕ} (w : Fin Nx → Fin Ny → ℂ)
    (i' : Fin Nx) (j' : Fin Ny) : ℂ := ∑ i : Fin Nx, ∑ j : Fin Ny, w i j *
      Complex.exp (-2 * Complex.I * Real.pi *
        ((i.1 : ℂ) * (i'.1 : ℂ) / (Nx : ℂ) + (j.1 : ℂ) * (j'.1 : ℂ) / (Ny : ℂ)))
theorem forwardDFT2D_def {Nx Ny : ℕ} (w : Fin Nx → Fin Ny → ℂ) : forwardDFT2D w = fun i' j' ↦
    ∑ i : Fin Nx, ∑ j : Fin Ny, w i j * Complex.exp (-2 * Complex.I * Real.pi *
      ((i.1 : ℂ) * (i'.1 : ℂ) / (Nx : ℂ) + (j.1 : ℂ) * (j'.1 : ℂ) / (Ny : ℂ))) := by rfl
@[simp, grind =] theorem forwardDFT2D_apply {Nx Ny : ℕ} (w : Fin Nx → Fin Ny → ℂ)
    (i' : Fin Nx) (j' : Fin Ny) : forwardDFT2D w i' j' = ∑ i : Fin Nx, ∑ j : Fin Ny, w i j *
      Complex.exp (-2 * Complex.I * Real.pi *
        ((i.1 : ℂ) * (i'.1 : ℂ) / (Nx : ℂ) + (j.1 : ℂ) * (j'.1 : ℂ) / (Ny : ℂ))) := by rfl

/-- Backward 2D Discrete Fourier Transform on `Fin Nx → Fin Ny → ℂ`. -/
noncomputable def backwardDFT2D {Nx Ny : ℕ} (wHat : Fin Nx → Fin Ny → ℂ)
    (i : Fin Nx) (j : Fin Ny) : ℂ := (1 / ((Nx : ℂ) * (Ny : ℂ))) * ∑ i' : Fin Nx, ∑ j' : Fin Ny,
      wHat i' j' * Complex.exp (2 * Complex.I * Real.pi *
        ((i.1 : ℂ) * (i'.1 : ℂ) / (Nx : ℂ) + (j.1 : ℂ) * (j'.1 : ℂ) / (Ny : ℂ)))
theorem backwardDFT2D_def {Nx Ny : ℕ} (wHat : Fin Nx → Fin Ny → ℂ) : backwardDFT2D wHat =
    fun i j ↦ (1 / ((Nx : ℂ) * (Ny : ℂ))) * ∑ i' : Fin Nx, ∑ j' : Fin Ny, wHat i' j' *
      Complex.exp (2 * Complex.I * Real.pi *
        ((i.1 : ℂ) * (i'.1 : ℂ) / (Nx : ℂ) + (j.1 : ℂ) * (j'.1 : ℂ) / (Ny : ℂ))) := by rfl
@[simp, grind =] theorem backwardDFT2D_apply {Nx Ny : ℕ} (wHat : Fin Nx → Fin Ny → ℂ)
    (i : Fin Nx) (j : Fin Ny) : backwardDFT2D wHat i j = (1 / ((Nx : ℂ) * (Ny : ℂ))) *
      ∑ i' : Fin Nx, ∑ j' : Fin Ny, wHat i' j' * Complex.exp (2 * Complex.I * Real.pi *
        ((i.1 : ℂ) * (i'.1 : ℂ) / (Nx : ℂ) + (j.1 : ℂ) * (j'.1 : ℂ) / (Ny : ℂ))) := by rfl

/-- Iterated 1D factorization of `forwardDFT2D`. -/
theorem forwardDFT2D_eq_iterated_forwardDFT1D {Nx Ny : ℕ}
    (w : Fin Nx → Fin Ny → ℂ) (i' : Fin Nx) (j' : Fin Ny) :
    forwardDFT2D w i' j' = forwardDFT1D (fun i ↦ forwardDFT1D (w i) j') i' := by
  simp only [forwardDFT2D_apply, forwardDFT1D_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_assoc (w i _), ← Complex.exp_add]; congr 2; ring

private lemma forwardDFT2D_swap {Nx Ny : ℕ} (w : Fin Nx → Fin Ny → ℂ) (i' : Fin Nx) (j' : Fin Ny) :
    forwardDFT2D (fun j i ↦ w i j) j' i' = forwardDFT2D w i' j' := by
  rw [forwardDFT2D_apply, forwardDFT2D_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring

/-- Iterated 1D factorization of `backwardDFT2D`. -/
theorem backwardDFT2D_eq_iterated_backwardDFT1D {Nx Ny : ℕ}
    (wHat : Fin Nx → Fin Ny → ℂ) (i : Fin Nx) (j : Fin Ny) :
    backwardDFT2D wHat i j = backwardDFT1D (fun i' ↦ backwardDFT1D (wHat i') j) i := by
  simp only [backwardDFT2D_apply, backwardDFT1D_apply, Finset.mul_sum, Finset.sum_mul,
    div_eq_mul_inv, mul_inv]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  have hexp : Complex.exp (2 * Complex.I * Real.pi *
      ((i.1 : ℂ) * (i'.1 : ℂ) * (Nx : ℂ)⁻¹ + (j.1 : ℂ) * (j'.1 : ℂ) * (Ny : ℂ)⁻¹)) =
    Complex.exp (2 * Complex.I * Real.pi * ((j.1 : ℂ) * (j'.1 : ℂ) * (Ny : ℂ)⁻¹)) *
      Complex.exp (2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) * (Nx : ℂ)⁻¹)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma backwardDFT2D_eq_iterated_backwardDFT1D_swap {Nx Ny : ℕ}
    (wHat : Fin Nx → Fin Ny → ℂ) (i : Fin Nx) (j : Fin Ny) :
    backwardDFT2D wHat i j = backwardDFT1D (fun j' ↦ backwardDFT1D (fun i' ↦ wHat i' j') i) j := by
  rw [backwardDFT2D_apply, Finset.sum_comm]
  simp only [backwardDFT1D_apply, Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv, mul_inv]
  refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  have hexp : Complex.exp (2 * Complex.I * Real.pi *
      ((i.1 : ℂ) * (i'.1 : ℂ) * (Nx : ℂ)⁻¹ + (j.1 : ℂ) * (j'.1 : ℂ) * (Ny : ℂ)⁻¹)) =
    Complex.exp (2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) * (Nx : ℂ)⁻¹)) *
      Complex.exp (2 * Complex.I * Real.pi * ((j.1 : ℂ) * (j'.1 : ℂ) * (Ny : ℂ)⁻¹)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Left inverse identity `backwardDFT2D (forwardDFT2D w) = w` when `Nx, Ny > 0`. -/
@[simp] theorem backwardDFT2D_forwardDFT2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (w : Fin Nx → Fin Ny → ℂ) : backwardDFT2D (forwardDFT2D w) = w := by
  ext i j; rw [backwardDFT2D_eq_iterated_backwardDFT1D,
    show (fun i' : Fin Nx ↦ backwardDFT1D (forwardDFT2D w i') j) =
        forwardDFT1D (fun i₀ ↦ w i₀ j) from funext fun i' ↦ by
      rw [show forwardDFT2D w i' = forwardDFT1D (fun j₀ ↦ forwardDFT1D (fun i₀ ↦ w i₀ j₀) i') from
        funext fun j' ↦ (forwardDFT2D_swap w i' j').symm.trans
          (forwardDFT2D_eq_iterated_forwardDFT1D _ j' i'), backwardDFT1D_forwardDFT1D],
    backwardDFT1D_forwardDFT1D]

/-- Right inverse identity `forwardDFT2D (backwardDFT2D wHat) = wHat` when `Nx, Ny > 0`. -/
@[simp] theorem forwardDFT2D_backwardDFT2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (wHat : Fin Nx → Fin Ny → ℂ) : forwardDFT2D (backwardDFT2D wHat) = wHat := by
  ext i' j'; rw [forwardDFT2D_eq_iterated_forwardDFT1D,
    show (fun i : Fin Nx ↦ forwardDFT1D (backwardDFT2D wHat i) j') =
        backwardDFT1D (fun i₀' ↦ wHat i₀' j') from funext fun i ↦ by
      rw [funext (backwardDFT2D_eq_iterated_backwardDFT1D_swap wHat i),
        forwardDFT1D_backwardDFT1D],
    forwardDFT1D_backwardDFT1D]

/-! ### 2. Makhoul Spatial Permutations `FCT-Pre` and `iFCT-Post` -/

/-- One-dimensional Makhoul `FCT-Pre` index map sending `[0, ⌊(N-1)/2⌋]` to `2i` and
`[⌊(N+1)/2⌋, N-1]` to `2N - 2i - 1`. -/
def fctPreIndex1D {N : ℕ} (i : Fin N) : Fin N :=
  if h : 2 * i.1 < N then ⟨2 * i.1, h⟩ else ⟨2 * N - 2 * i.1 - 1, by omega⟩
theorem fctPreIndex1D_def {N : ℕ} : fctPreIndex1D (N := N) = fun i ↦
    if h : 2 * i.1 < N then ⟨2 * i.1, h⟩ else ⟨2 * N - 2 * i.1 - 1, by omega⟩ := by rfl
@[simp, grind =] theorem fctPreIndex1D_apply {N : ℕ} (i : Fin N) : fctPreIndex1D i =
    if h : 2 * i.1 < N then ⟨2 * i.1, h⟩ else ⟨2 * N - 2 * i.1 - 1, by omega⟩ := by rfl

/-- One-dimensional Makhoul `iFCT-Post` index map sending even `i` to `i / 2` and odd `i` to
`N - (i + 1) / 2`. -/
def iFctPostIndex1D {N : ℕ} (i : Fin N) : Fin N :=
  if h : i.1 % 2 = 0 then ⟨i.1 / 2, by omega⟩ else ⟨N - (i.1 + 1) / 2, by omega⟩
theorem iFctPostIndex1D_def {N : ℕ} : iFctPostIndex1D (N := N) = fun i ↦
    if h : i.1 % 2 = 0 then ⟨i.1 / 2, by omega⟩ else ⟨N - (i.1 + 1) / 2, by omega⟩ := by rfl
@[simp, grind =] theorem iFctPostIndex1D_apply {N : ℕ} (i : Fin N) : iFctPostIndex1D i =
    if h : i.1 % 2 = 0 then ⟨i.1 / 2, by omega⟩ else ⟨N - (i.1 + 1) / 2, by omega⟩ := by rfl

/-- `fctPreIndex1D` is a left inverse of `iFctPostIndex1D` for every `N : ℕ`. -/
theorem fctPreIndex1D_iFctPostIndex1D {N : ℕ} (i : Fin N) :
    fctPreIndex1D (iFctPostIndex1D i) = i := by
  by_cases h : i.1 % 2 = 0
  · have hlt : 2 * (i.1 / 2) < N := by omega
    ext; simp [iFctPostIndex1D_apply, fctPreIndex1D_apply, h, hlt]; omega
  · have hge : ¬ 2 * (N - (i.1 + 1) / 2) < N := by omega
    ext; simp [iFctPostIndex1D_apply, fctPreIndex1D_apply, h, hge]; omega

/-- `iFctPostIndex1D` is a left inverse of `fctPreIndex1D` for every `N : ℕ`. -/
theorem iFctPostIndex1D_fctPreIndex1D {N : ℕ} (i : Fin N) :
    iFctPostIndex1D (fctPreIndex1D i) = i := by
  by_cases h : 2 * i.1 < N
  · have hev : (2 * i.1) % 2 = 0 := by omega
    ext; simp [fctPreIndex1D_apply, iFctPostIndex1D_apply, h, hev]
  · have hodd : ¬ (2 * N - 2 * i.1 - 1) % 2 = 0 := by omega
    ext; simp [fctPreIndex1D_apply, iFctPostIndex1D_apply, h, hodd]; omega

/-- Equivalence `Equiv.Perm (Fin N)` bundling `fctPreIndex1D` with inverse `iFctPostIndex1D`. -/
def fctPrePerm1D (N : ℕ) : Equiv.Perm (Fin N) where
  toFun := fctPreIndex1D; invFun := iFctPostIndex1D
  left_inv := iFctPostIndex1D_fctPreIndex1D; right_inv := fctPreIndex1D_iFctPostIndex1D
theorem fctPrePerm1D_def (N : ℕ) : fctPrePerm1D N =
    ⟨fctPreIndex1D, iFctPostIndex1D, iFctPostIndex1D_fctPreIndex1D,
      fctPreIndex1D_iFctPostIndex1D⟩ := by rfl
@[simp, grind =] theorem fctPrePerm1D_apply (N : ℕ) (i : Fin N) :
    fctPrePerm1D N i = fctPreIndex1D i := by rfl
@[simp, grind =] theorem fctPrePerm1D_symm_apply (N : ℕ) (i : Fin N) :
    (fctPrePerm1D N).symm i = iFctPostIndex1D i := by rfl

/-- Explicit lower-half (`i ≤ (N - 1) / 2`) and upper-half (`(N + 1) / 2 ≤ i`) value formulas
for `fctPreIndex1D`. -/
theorem fctPreIndex1D_val_cases {N : ℕ} (i : Fin N) :
    (i.1 ≤ (N - 1) / 2 → (fctPreIndex1D i).1 = 2 * i.1) ∧
      ((N + 1) / 2 ≤ i.1 → (fctPreIndex1D i).1 = 2 * N - 2 * i.1 - 1) := by
  rw [fctPreIndex1D_apply]; constructor <;> intro _ <;> split_ifs <;> dsimp <;> omega

/-- Explicit even (`0, 2, …, 2 * ((N - 1) / 2)`) and odd (`1, 3, …, 2 * (N / 2) - 1`) value
formulas for `iFctPostIndex1D`. -/
theorem iFctPostIndex1D_val_cases {N : ℕ} (i : Fin N) :
    (i.1 % 2 = 0 ∧ i.1 ≤ 2 * ((N - 1) / 2) ↔
        i.1 % 2 = 0 ∧ (iFctPostIndex1D i).1 = i.1 / 2) ∧
      (i.1 % 2 = 1 ∧ i.1 + 1 ≤ 2 * (N / 2) ↔
        i.1 % 2 = 1 ∧ (iFctPostIndex1D i).1 = N - (i.1 + 1) / 2) := by
  rw [iFctPostIndex1D_apply]; split_ifs <;> dsimp <;> omega

/-- Two-dimensional Makhoul `FCT-Pre` spatial reordering on `Fin Nx → Fin Ny → ℝ`. -/
def fctPre2D {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  v (fctPreIndex1D i) (fctPreIndex1D j)
theorem fctPre2D_def {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ) :
    fctPre2D v = fun i j ↦ v (fctPreIndex1D i) (fctPreIndex1D j) := by rfl
@[simp, grind =] theorem fctPre2D_apply {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) : fctPre2D v i j = v (fctPreIndex1D i) (fctPreIndex1D j) := by rfl

/-- Two-dimensional Makhoul `iFCT-Post` spatial reordering on `Fin Nx → Fin Ny → ℝ`. -/
def iFctPost2D {Nx Ny : ℕ} (w : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  w (iFctPostIndex1D i) (iFctPostIndex1D j)
theorem iFctPost2D_def {Nx Ny : ℕ} (w : Fin Nx → Fin Ny → ℝ) :
    iFctPost2D w = fun i j ↦ w (iFctPostIndex1D i) (iFctPostIndex1D j) := by rfl
@[simp, grind =] theorem iFctPost2D_apply {Nx Ny : ℕ} (w : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) :
    iFctPost2D w i j = w (iFctPostIndex1D i) (iFctPostIndex1D j) := by rfl

/-- Piecewise four-quadrant formula for `fctPre2D` with half-index cutoffs `(N - 1) / 2`. -/
theorem fctPre2D_eq_quadrants {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    fctPre2D v i j =
      if hi : i.1 ≤ (Nx - 1) / 2 then
        if hj : j.1 ≤ (Ny - 1) / 2 then v ⟨2 * i.1, by omega⟩ ⟨2 * j.1, by omega⟩
        else v ⟨2 * i.1, by omega⟩ ⟨2 * Ny - 2 * j.1 - 1, by omega⟩
      else
        if hj : j.1 ≤ (Ny - 1) / 2 then v ⟨2 * Nx - 2 * i.1 - 1, by omega⟩ ⟨2 * j.1, by omega⟩
        else v ⟨2 * Nx - 2 * i.1 - 1, by omega⟩ ⟨2 * Ny - 2 * j.1 - 1, by omega⟩ := by
  rw [fctPre2D_apply, fctPreIndex1D_apply, fctPreIndex1D_apply]
  split_ifs <;> first | rfl | omega

/-- Piecewise four-quadrant parity formula for `iFctPost2D`. -/
theorem iFctPost2D_eq_quadrants {Nx Ny : ℕ} (w : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    iFctPost2D w i j =
      if hi : i.1 % 2 = 0 then
        if hj : j.1 % 2 = 0 then w ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩
        else w ⟨i.1 / 2, by omega⟩ ⟨Ny - (j.1 + 1) / 2, by omega⟩
      else
        if hj : j.1 % 2 = 0 then w ⟨Nx - (i.1 + 1) / 2, by omega⟩ ⟨j.1 / 2, by omega⟩
        else w ⟨Nx - (i.1 + 1) / 2, by omega⟩ ⟨Ny - (j.1 + 1) / 2, by omega⟩ := by
  rw [iFctPost2D_apply, iFctPostIndex1D_apply, iFctPostIndex1D_apply]; split_ifs <;> rfl

/-- `iFctPost2D` is a left inverse of `fctPre2D`. -/
@[simp] theorem iFctPost2D_fctPre2D {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ) :
    iFctPost2D (fctPre2D v) = v := by
  ext i j; rw [iFctPost2D_apply, fctPre2D_apply, fctPreIndex1D_iFctPostIndex1D,
    fctPreIndex1D_iFctPostIndex1D]

/-- `fctPre2D` is a left inverse of `iFctPost2D`. -/
@[simp] theorem fctPre2D_iFctPost2D {Nx Ny : ℕ} (w : Fin Nx → Fin Ny → ℝ) :
    fctPre2D (iFctPost2D w) = w := by
  ext i j; rw [fctPre2D_apply, iFctPost2D_apply, iFctPostIndex1D_fctPreIndex1D,
    iFctPostIndex1D_fctPreIndex1D]

/-! ### 3. Forward Fast Cosine Transform `FCT` and Equivalence with `forwardDCT2D` -/

/-- Frequency-domain post-processing `FCT-Post` mapping `\hat{w} : Fin Nx → Fin Ny → ℂ`
to `\hat{v} : Fin Nx → Fin Ny → ℝ`. -/
noncomputable def fctPost2D {Nx Ny : ℕ} (wHat : Fin Nx → Fin Ny → ℂ)
    (i' : Fin Nx) (j' : Fin Ny) : ℝ :=
  if hj' : j'.1 = 0 then
    (Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) * wHat i' ⟨0, by omega⟩).re
  else (1 / 2 : ℝ) * (Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
    (Complex.exp (-Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) * wHat i' j' +
      Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
        wHat i' ⟨Ny - j'.1, by omega⟩)).re
theorem fctPost2D_def {Nx Ny : ℕ} (wHat : Fin Nx → Fin Ny → ℂ) : fctPost2D wHat = fun i' j' ↦
    if hj' : j'.1 = 0 then
      (Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) * wHat i' ⟨0, by omega⟩).re
    else (1 / 2 : ℝ) * (Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
      (Complex.exp (-Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) * wHat i' j' +
        Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
          wHat i' ⟨Ny - j'.1, by omega⟩)).re := by rfl
@[simp, grind =] theorem fctPost2D_apply {Nx Ny : ℕ} (wHat : Fin Nx → Fin Ny → ℂ)
    (i' : Fin Nx) (j' : Fin Ny) : fctPost2D wHat i' j' =
      if hj' : j'.1 = 0 then
        (Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
          wHat i' ⟨0, by omega⟩).re
      else (1 / 2 : ℝ) * (Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
        (Complex.exp (-Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) * wHat i' j' +
          Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
            wHat i' ⟨Ny - j'.1, by omega⟩)).re := by rfl

/-- Three-phase Makhoul 2D forward Fast Cosine Transform `FCT`. -/
noncomputable def fct2D {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ) (i' : Fin Nx) (j' : Fin Ny) : ℝ :=
  fctPost2D (forwardDFT2D fun i j ↦ (fctPre2D v i j : ℂ)) i' j'
theorem fct2D_def {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ) : fct2D v = fun i' j' ↦
    fctPost2D (forwardDFT2D fun i j ↦ (fctPre2D v i j : ℂ)) i' j' := by rfl
@[simp, grind =] theorem fct2D_apply {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ)
    (i' : Fin Nx) (j' : Fin Ny) :
    fct2D v i' j' = fctPost2D (forwardDFT2D fun i j ↦ (fctPre2D v i j : ℂ)) i' j' := by rfl

private lemma iFctPostIndex1D_cast_even {N : ℕ} {k : Fin N} (hk : k.1 % 2 = 0) :
    ((iFctPostIndex1D k).1 : ℂ) = (k.1 : ℂ) / 2 := by
  have hnat : 2 * (iFctPostIndex1D k).1 = k.1 := by
    rw [iFctPostIndex1D_apply]; simp only [hk, ↓reduceDIte]; omega
  linear_combination (by exact_mod_cast hnat : (2 : ℂ) * ((iFctPostIndex1D k).1 : ℂ) = k.1) / 2

private lemma iFctPostIndex1D_cast_odd {N : ℕ} {k : Fin N} (hk : ¬ k.1 % 2 = 0) :
    ((iFctPostIndex1D k).1 : ℂ) = (N : ℂ) - ((k.1 : ℂ) + 1) / 2 := by
  have hnat : 2 * (iFctPostIndex1D k).1 + k.1 + 1 = 2 * N := by
    rw [iFctPostIndex1D_apply]; simp only [hk, ↓reduceDIte]; omega
  linear_combination
    (by exact_mod_cast hnat : (2 : ℂ) * ((iFctPostIndex1D k).1 : ℂ) + k.1 + 1 = 2 * N) / 2

private lemma forwardDFT1D_fctPreIndex1D_mul_exp {N : ℕ} (u : Fin N → ℂ) (i' : Fin N) :
    Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (N : ℂ))) *
        forwardDFT1D (fun i ↦ u (fctPreIndex1D i)) i' =
      ∑ k : Fin N, u k * Complex.exp ((if k.1 % 2 = 0 then -1 else 1) * Complex.I * Real.pi *
        ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (N : ℂ))) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i'.isLt).ne'
  rw [forwardDFT1D_apply, Finset.mul_sum, ← (fctPrePerm1D N).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fctPrePerm1D_symm_apply, fctPreIndex1D_iFctPostIndex1D, ← mul_assoc,
    mul_comm (Complex.exp _) (u k), mul_assoc, ← Complex.exp_add]; congr 1
  by_cases hk : k.1 % 2 = 0
  · simp only [hk, ↓reduceIte, iFctPostIndex1D_cast_even hk]; congr 1; ring
  · simp only [hk, ↓reduceIte]
    have hexp : -Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (N : ℂ)) +
          -2 * Complex.I * Real.pi * (((iFctPostIndex1D k).1 : ℂ) * (i'.1 : ℂ) / (N : ℂ)) =
        ((- (i'.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + 1 * Complex.I * Real.pi *
          ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (N : ℂ)) := by
      rw [iFctPostIndex1D_cast_odd hk]; push_cast; field_simp [hN]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma cos_iFctPostIndex1D_arg {N : ℕ} (l j' : Fin N) :
    Complex.cos (Real.pi * ((4 * ((iFctPostIndex1D l).1 : ℂ) + 1) * (j'.1 : ℂ)) / (2 * (N : ℂ))) =
      Complex.cos (Real.pi * ((2 * (l.1 : ℂ) + 1) * (j'.1 : ℂ)) / (2 * (N : ℂ))) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt j'.isLt).ne'
  by_cases hl : l.1 % 2 = 0
  · rw [iFctPostIndex1D_cast_even hl]; congr 1; ring
  · have harg : Real.pi * ((4 * ((iFctPostIndex1D l).1 : ℂ) + 1) * (j'.1 : ℂ)) / (2 * (N : ℂ)) =
        -(Real.pi * ((2 * (l.1 : ℂ) + 1) * (j'.1 : ℂ)) / (2 * (N : ℂ))) +
          (j'.1 : ℕ) * (2 * Real.pi) := by
      rw [iFctPostIndex1D_cast_odd hl]; field_simp [hN]; ring
    rw [harg, Complex.cos_periodic.nat_mul, Complex.cos_neg]

private noncomputable def fctPost1DC {N : ℕ} (uHat : Fin N → ℂ) (j' : Fin N) : ℂ :=
  if hj' : j'.1 = 0 then uHat ⟨0, by omega⟩
  else (1 / 2 : ℂ) * (Complex.exp (-Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (N : ℂ))) * uHat j' +
    Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (N : ℂ))) * uHat ⟨N - j'.1, by omega⟩)

private lemma fctPost1DC_forwardDFT1D_fctPreIndex1D {N : ℕ} (u : Fin N → ℂ) (j' : Fin N) :
    fctPost1DC (forwardDFT1D fun j ↦ u (fctPreIndex1D j)) j' = ∑ l : Fin N, u l *
      Complex.cos (Real.pi * ((2 * (l.1 : ℂ) + 1) * (j'.1 : ℂ)) / (2 * (N : ℂ))) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt j'.isLt).ne'
  dsimp only [fctPost1DC]
  by_cases hj' : j'.1 = 0
  · simp only [hj', ↓reduceDIte, forwardDFT1D_apply, Nat.cast_zero, mul_zero, zero_div,
      Complex.exp_zero, mul_one, Complex.cos_zero]
    rw [← (fctPrePerm1D N).symm.sum_comp]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [fctPrePerm1D_symm_apply, fctPreIndex1D_iFctPostIndex1D]
  · simp only [hj', ↓reduceDIte, forwardDFT1D_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← (fctPrePerm1D N).symm.sum_comp]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [fctPrePerm1D_symm_apply, fctPreIndex1D_iFctPostIndex1D]
    set m : Fin N := iFctPostIndex1D l
    set θ : ℂ := Real.pi * ((4 * (m.1 : ℂ) + 1) * (j'.1 : ℂ)) / (2 * (N : ℂ))
    have h1 : Complex.exp (-Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (N : ℂ))) *
        (u l * Complex.exp (-2 * Complex.I * Real.pi * ((m.1 : ℂ) * (j'.1 : ℂ) / (N : ℂ)))) =
      u l * Complex.exp (-θ * Complex.I) := by
      rw [← mul_assoc, mul_comm (Complex.exp _) (u l), mul_assoc, ← Complex.exp_add]
      congr 2; dsimp [θ]; field_simp [hN]; ring
    have h2 : Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (N : ℂ))) *
        (u l * Complex.exp (-2 * Complex.I * Real.pi *
          ((m.1 : ℂ) * ((N - j'.1 : ℕ) : ℂ) / (N : ℂ)))) = u l * Complex.exp (θ * Complex.I) := by
      rw [Nat.cast_sub j'.isLt.le, ← mul_assoc, mul_comm (Complex.exp _) (u l), mul_assoc,
        ← Complex.exp_add]
      have hexp : Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (N : ℂ)) +
          -2 * Complex.I * Real.pi * ((m.1 : ℂ) * ((N : ℂ) - (j'.1 : ℂ)) / (N : ℂ)) =
        ((- (m.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + θ * Complex.I := by
        push_cast; dsimp [θ]; field_simp [hN]; ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [h1, h2, show (1 / 2 : ℂ) * (u l * Complex.exp (-θ * Complex.I) +
        u l * Complex.exp (θ * Complex.I)) =
      u l * ((1 / 2 : ℂ) * (Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I))) by ring,
      ← Complex.two_cos, show (1 / 2 : ℂ) * (2 * Complex.cos θ) = Complex.cos θ by ring]
    dsimp [θ, m]; rw [cos_iFctPostIndex1D_arg]

/-- Makhoul's three-phase 2D `fct2D` computes the exact 2D Type-II Discrete Cosine Transform
`forwardDCT2D` for all grid dimensions `Nx Ny : ℕ`. -/
theorem fct2D_eq_forwardDCT2D {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ) :
    fct2D v = forwardDCT2D v := by
  ext i' j'
  have hpost : fct2D v i' j' = (Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
      fctPost1DC (forwardDFT2D (fun i j ↦ (fctPre2D v i j : ℂ)) i') j').re := by
    rw [fct2D_apply, fctPost2D_apply]; dsimp only [fctPost1DC]; split_ifs with hj'
    · rfl
    · set ex := Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ)))
      set S := Complex.exp (-Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
          forwardDFT2D (fun i j ↦ (fctPre2D v i j : ℂ)) i' j' +
        Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
          forwardDFT2D (fun i j ↦ (fctPre2D v i j : ℂ)) i' ⟨Ny - j'.1, by omega⟩
      rw [show ex * ((1 / 2 : ℂ) * S) = (((1 / 2 : ℝ) : ℂ) * (ex * S)) by push_cast; ring,
        Complex.re_ofReal_mul]
  have hlin : Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
        fctPost1DC (forwardDFT2D (fun i j ↦ (fctPre2D v i j : ℂ)) i') j' =
      fctPost1DC (forwardDFT1D fun j ↦
        (Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
          forwardDFT1D (fun i ↦ (v (fctPreIndex1D i) (fctPreIndex1D j) : ℂ)) i')) j' := by
    have hw (b : Fin Ny) : Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
          forwardDFT2D (fun i j ↦ (fctPre2D v i j : ℂ)) i' b =
        forwardDFT1D (fun j ↦ Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
          forwardDFT1D (fun i ↦ (v (fctPreIndex1D i) (fctPreIndex1D j) : ℂ)) i') b := by
      rw [← forwardDFT2D_swap, forwardDFT2D_eq_iterated_forwardDFT1D, forwardDFT1D_apply,
        forwardDFT1D_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [fctPre2D_apply]; ring
    dsimp only [fctPost1DC]; split_ifs with hj'
    · exact hw ⟨0, by omega⟩
    · rw [← hw j', ← hw ⟨Ny - j'.1, by omega⟩]; ring
  have hx (l : Fin Ny) := forwardDFT1D_fctPreIndex1D_mul_exp (fun a ↦ (v a l : ℂ)) i'
  rw [hpost, hlin, fctPost1DC_forwardDFT1D_fctPreIndex1D (fun l ↦
    Complex.exp (-Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
      forwardDFT1D (fun i ↦ (v (fctPreIndex1D i) l : ℂ)) i')]
  simp_rw [hx, Finset.sum_mul]; rw [Finset.sum_comm, Complex.re_sum]; simp_rw [Complex.re_sum]
  rw [forwardDCT2D_apply]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  set θx : ℝ := Real.pi * ((2 * (k.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (Nx : ℝ))
  set θy : ℝ := Real.pi * ((2 * (l.1 : ℝ) + 1) * (j'.1 : ℝ)) / (2 * (Ny : ℝ))
  have hcosy : Complex.cos (Real.pi * ((2 * (l.1 : ℂ) + 1) * (j'.1 : ℂ)) / (2 * (Ny : ℂ))) =
      (Real.cos θy : ℂ) := by rw [Complex.ofReal_cos]; congr 1; dsimp [θy]; push_cast; ring
  set ex : ℂ := Complex.exp ((if k.1 % 2 = 0 then -1 else 1) * Complex.I * Real.pi *
    ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (Nx : ℂ)))
  have hexpx : ex.re = Real.cos θx := by
    dsimp [ex]; by_cases hk : k.1 % 2 = 0 <;> simp only [hk, ↓reduceIte]
    · rw [show -1 * Complex.I * Real.pi * ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (Nx : ℂ)) =
        ((-θx : ℝ) : ℂ) * Complex.I by dsimp [θx]; push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [show 1 * Complex.I * Real.pi * ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (Nx : ℂ)) =
        (θx : ℂ) * Complex.I by dsimp [θx]; push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [hcosy, show (v k l : ℂ) * ex * (Real.cos θy : ℂ) =
      ((v k l * Real.cos θy : ℝ) : ℂ) * ex by push_cast; ring, Complex.re_ofReal_mul, hexpx]
  dsimp [θx, θy]; ring

/-! ### 4. Backward Fast Cosine Transform `iFCT` and Equivalence with `backwardDCT2D` -/

/-- Frequency-domain pre-processing `iFCT-Pre` mapping `\hat{v} : Fin Nx → Fin Ny → ℝ`
to `\hat{w} : Fin Nx → Fin Ny → ℂ`. -/
noncomputable def iFctPre2D {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ)
    (i' : Fin Nx) (j' : Fin Ny) : ℂ :=
  if hi' : i'.1 = 0 then
    if hj' : j'.1 = 0 then (vHat ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ)
    else Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
      ((vHat ⟨0, by omega⟩ j' : ℂ) - Complex.I * (vHat ⟨0, by omega⟩ ⟨Ny - j'.1, by omega⟩ : ℂ))
  else
    if hj' : j'.1 = 0 then Complex.exp (Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
      ((vHat i' ⟨0, by omega⟩ : ℂ) - Complex.I * (vHat ⟨Nx - i'.1, by omega⟩ ⟨0, by omega⟩ : ℂ))
    else Complex.exp (Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
      Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
      (((vHat i' j' : ℂ) - (vHat ⟨Nx - i'.1, by omega⟩ ⟨Ny - j'.1, by omega⟩ : ℂ)) -
        Complex.I * ((vHat ⟨Nx - i'.1, by omega⟩ j' : ℂ) + (vHat i' ⟨Ny - j'.1, by omega⟩ : ℂ)))
theorem iFctPre2D_def {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ) : iFctPre2D vHat = fun i' j' ↦
    if hi' : i'.1 = 0 then
      if hj' : j'.1 = 0 then (vHat ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ)
      else Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
        ((vHat ⟨0, by omega⟩ j' : ℂ) - Complex.I * (vHat ⟨0, by omega⟩ ⟨Ny - j'.1, by omega⟩ : ℂ))
    else
      if hj' : j'.1 = 0 then Complex.exp (Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
        ((vHat i' ⟨0, by omega⟩ : ℂ) - Complex.I * (vHat ⟨Nx - i'.1, by omega⟩ ⟨0, by omega⟩ : ℂ))
      else Complex.exp (Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
        Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
        (((vHat i' j' : ℂ) - (vHat ⟨Nx - i'.1, by omega⟩ ⟨Ny - j'.1, by omega⟩ : ℂ)) -
          Complex.I *
            ((vHat ⟨Nx - i'.1, by omega⟩ j' : ℂ) + (vHat i' ⟨Ny - j'.1, by omega⟩ : ℂ))) := by rfl
@[simp, grind =] theorem iFctPre2D_apply {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ)
    (i' : Fin Nx) (j' : Fin Ny) : iFctPre2D vHat i' j' =
      if hi' : i'.1 = 0 then
        if hj' : j'.1 = 0 then (vHat ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ)
        else Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
          ((vHat ⟨0, by omega⟩ j' : ℂ) -
            Complex.I * (vHat ⟨0, by omega⟩ ⟨Ny - j'.1, by omega⟩ : ℂ))
      else
        if hj' : j'.1 = 0 then Complex.exp (Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
          ((vHat i' ⟨0, by omega⟩ : ℂ) -
            Complex.I * (vHat ⟨Nx - i'.1, by omega⟩ ⟨0, by omega⟩ : ℂ))
        else Complex.exp (Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
          Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
          (((vHat i' j' : ℂ) - (vHat ⟨Nx - i'.1, by omega⟩ ⟨Ny - j'.1, by omega⟩ : ℂ)) -
            Complex.I *
              ((vHat ⟨Nx - i'.1, by omega⟩ j' : ℂ) + (vHat i' ⟨Ny - j'.1, by omega⟩ : ℂ))) := by rfl

private noncomputable def iFctPre1DC {N : ℕ} (uHat : Fin N → ℂ) (i' : Fin N) : ℂ :=
  if hi' : i'.1 = 0 then uHat i'
  else Complex.exp (Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (N : ℂ))) *
    (uHat i' - Complex.I * uHat ⟨N - i'.1, by omega⟩)

private lemma iFctPre2D_eq_iterated_iFctPre1DC {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ)
    (i' : Fin Nx) (j' : Fin Ny) :
    iFctPre2D vHat i' j' =
      iFctPre1DC (fun a ↦ iFctPre1DC (fun b ↦ (vHat a b : ℂ)) j') i' := by
  rw [iFctPre2D_apply]; dsimp only [iFctPre1DC]
  by_cases hi' : i'.1 = 0 <;> by_cases hj' : j'.1 = 0
  · have hi0 : (⟨0, by omega⟩ : Fin Nx) = i' := Fin.ext hi'.symm
    have hj0 : (⟨0, by omega⟩ : Fin Ny) = j' := Fin.ext hj'.symm
    simp [hi', hj', hi0, hj0]
  · have hi0 : (⟨0, by omega⟩ : Fin Nx) = i' := Fin.ext hi'.symm
    simp [hi', hj', hi0]
  · have hj0 : (⟨0, by omega⟩ : Fin Ny) = j' := Fin.ext hj'.symm
    simp [hi', hj', hj0]
  · simp only [hi', hj', ↓reduceDIte]
    linear_combination -Complex.exp (Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (Nx : ℂ))) *
      Complex.exp (Complex.I * Real.pi * (j'.1 : ℂ) / (2 * (Ny : ℂ))) *
      (vHat ⟨Nx - i'.1, by omega⟩ ⟨Ny - j'.1, by omega⟩ : ℂ) * Complex.I_sq

private lemma backwardDFT1D_iFctPre1DC_iFctPostIndex1D {N : ℕ} [NeZero N]
    (uHat : Fin N → ℂ) (k : Fin N) :
    backwardDFT1D (iFctPre1DC uHat) (iFctPostIndex1D k) =
      (2 / (N : ℂ)) * ∑ i' : Fin N, uHat i' * (dctWeight i'.1 : ℂ) *
        Complex.cos (Real.pi * ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (N : ℂ))) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let z0 : Fin N := ⟨0, NeZero.pos N⟩
  let s : Finset (Fin N) := Finset.univ.erase z0
  set m : Fin N := iFctPostIndex1D k
  have hs_ne : ∀ i' ∈ s, i'.1 ≠ 0 := fun i' hi' h0 ↦ (Finset.ne_of_mem_erase hi') (Fin.ext h0)
  have hs_bij : (∑ i' ∈ s, if h : i'.1 = 0 then (0 : ℂ) else (-Complex.I) *
        uHat ⟨N - i'.1, by omega⟩ *
          Complex.exp ((Real.pi * ((4 * (m.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (N : ℂ))) *
            Complex.I)) = ∑ j' ∈ s, uHat j' *
      Complex.exp (-(Real.pi * ((4 * (m.1 : ℂ) + 1) * (j'.1 : ℂ)) / (2 * (N : ℂ))) *
        Complex.I) := by
    refine Finset.sum_bij (fun i' hi' ↦ ⟨N - i'.1, by have := hs_ne i' hi'; omega⟩)
      (fun i' hi' ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ by have := hs_ne i' hi'; have := congrArg Fin.val h; dsimp [z0] at this; omega,
         Finset.mem_univ _⟩)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ Fin.ext <| by
        have := hs_ne i₁ hi₁; have := hs_ne i₂ hi₂
        have hval := congrArg Fin.val heq; dsimp at hval; omega)
      (fun j' hj' ↦ ⟨⟨N - j'.1, by have := hs_ne j' hj'; omega⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ by have := hs_ne j' hj'; have := congrArg Fin.val h; dsimp [z0] at this; omega,
         Finset.mem_univ _⟩, Fin.ext <| by have := hs_ne j' hj'; dsimp; omega⟩)
      fun i' hi' ↦ ?_
    have hne := hs_ne i' hi'; simp only [hne, ↓reduceDIte]
    set j' : Fin N := ⟨N - i'.1, by omega⟩
    have hi'_sub : (i'.1 : ℂ) = (N : ℂ) - (j'.1 : ℂ) := by
      have : i'.1 + j'.1 = N := by dsimp [j']; omega
      linear_combination (by exact_mod_cast this : (i'.1 : ℂ) + (j'.1 : ℂ) = (N : ℂ))
    have harg : (Real.pi * ((4 * (m.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (N : ℂ))) * Complex.I =
        ((m.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi / 2 * Complex.I) +
          (-(Real.pi * ((4 * (m.1 : ℂ) + 1) * (j'.1 : ℂ)) / (2 * (N : ℂ))) * Complex.I) := by
      rw [hi'_sub]; push_cast; field_simp [hN]; ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_pi_div_two_mul_I, one_mul]
    linear_combination -uHat j' * Complex.exp
      (-(Real.pi * ((4 * (m.1 : ℂ) + 1) * (j'.1 : ℂ)) / (2 * (N : ℂ))) * Complex.I) * Complex.I_sq
  have hs_sum : (∑ i' ∈ s, iFctPre1DC uHat i' *
        Complex.exp (2 * Complex.I * Real.pi * ((m.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ)))) =
      ∑ i' ∈ s, 2 * (uHat i' * (dctWeight i'.1 : ℂ) *
        Complex.cos (Real.pi * ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (N : ℂ)))) := by
    have hrewrite : (∑ i' ∈ s, iFctPre1DC uHat i' *
          Complex.exp (2 * Complex.I * Real.pi * ((m.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ)))) =
        (∑ i' ∈ s, uHat i' * Complex.exp
            ((Real.pi * ((4 * (m.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (N : ℂ))) * Complex.I)) +
          ∑ i' ∈ s, if h : i'.1 = 0 then (0 : ℂ) else (-Complex.I) * uHat ⟨N - i'.1, by omega⟩ *
            Complex.exp ((Real.pi * ((4 * (m.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (N : ℂ))) *
              Complex.I) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i' hi' ↦ ?_
      have hne := hs_ne i' hi'; dsimp only [iFctPre1DC]; simp only [hne, ↓reduceDIte]
      have hexp : Complex.exp (Complex.I * Real.pi * (i'.1 : ℂ) / (2 * (N : ℂ))) *
            Complex.exp (2 * Complex.I * Real.pi * ((m.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ))) =
          Complex.exp ((Real.pi * ((4 * (m.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (N : ℂ))) *
            Complex.I) := by rw [← Complex.exp_add]; congr 1; field_simp [hN]; ring
      linear_combination (uHat i' - Complex.I * uHat ⟨N - i'.1, by omega⟩) * hexp
    rw [hrewrite, hs_bij, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    rw [dctWeight_of_ne_zero (hs_ne i' hi'), Complex.ofReal_one, mul_one, ← mul_add,
      ← Complex.two_cos]; dsimp [m]; rw [cos_iFctPostIndex1D_arg]; ring
  have hlhs : (∑ i' : Fin N, iFctPre1DC uHat i' *
        Complex.exp (2 * Complex.I * Real.pi * ((m.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ)))) =
      uHat z0 + ∑ i' ∈ s, iFctPre1DC uHat i' *
        Complex.exp (2 * Complex.I * Real.pi * ((m.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]; congr 1; dsimp [iFctPre1DC, z0]; simp
  have hrhs : (2 : ℂ) * (∑ i' : Fin N, uHat i' * (dctWeight i'.1 : ℂ) *
        Complex.cos (Real.pi * ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (N : ℂ)))) =
      uHat z0 + ∑ i' ∈ s, 2 * (uHat i' * (dctWeight i'.1 : ℂ) *
        Complex.cos (Real.pi * ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (N : ℂ)))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), mul_add, Finset.mul_sum]; congr 1
    dsimp [z0]; rw [dctWeight_zero]; push_cast
    simp only [mul_zero, zero_div, Complex.cos_zero, mul_one]; ring
  rw [backwardDFT1D_apply]
  change (1 / (N : ℂ)) * (∑ i' : Fin N, iFctPre1DC uHat i' *
    Complex.exp (2 * Complex.I * Real.pi * ((m.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ)))) = _
  rw [hlhs, hs_sum, ← hrhs]; ring

/-- Exact complex identity for the intermediate 2D inverse DFT in `iFCT`:
`backwardDFT2D (iFctPre2D vHat) i j = (fctPre2D (backwardDCT2D vHat) i j : ℂ)`. -/
theorem backwardDFT2D_iFctPre2D_eq_ofReal {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (vHat : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    backwardDFT2D (iFctPre2D vHat) i j = (fctPre2D (backwardDCT2D vHat) i j : ℂ) := by
  set k : Fin Nx := fctPreIndex1D i; set l : Fin Ny := fctPreIndex1D j
  nth_rw 1 [(iFctPostIndex1D_fctPreIndex1D i).symm, (iFctPostIndex1D_fctPreIndex1D j).symm]
  rw [backwardDFT2D_eq_iterated_backwardDFT1D_swap]
  have hx (j' : Fin Ny) : backwardDFT1D (fun i' ↦ iFctPre2D vHat i' j') (iFctPostIndex1D k) =
      (2 / (Nx : ℂ)) * ∑ i' : Fin Nx, iFctPre1DC (fun b ↦ (vHat i' b : ℂ)) j' *
        (dctWeight i'.1 : ℂ) *
          Complex.cos (Real.pi * ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (Nx : ℂ))) := by
    rw [show (fun i' : Fin Nx ↦ iFctPre2D vHat i' j') =
        iFctPre1DC (fun a ↦ iFctPre1DC (fun b ↦ (vHat a b : ℂ)) j') from
      funext fun i' ↦ iFctPre2D_eq_iterated_iFctPre1DC vHat i' j']
    exact backwardDFT1D_iFctPre1DC_iFctPostIndex1D _ k
  have houter : backwardDFT1D
        (fun j' ↦ backwardDFT1D (fun i' ↦ iFctPre2D vHat i' j') (iFctPostIndex1D k))
        (iFctPostIndex1D l) =
      (2 / (Nx : ℂ)) * ∑ i' : Fin Nx, (dctWeight i'.1 : ℂ) *
        Complex.cos (Real.pi * ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (Nx : ℂ))) *
        backwardDFT1D (iFctPre1DC fun b ↦ (vHat i' b : ℂ)) (iFctPostIndex1D l) := by
    simp_rw [hx, backwardDFT1D_apply]; simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [houter]; simp_rw [backwardDFT1D_iFctPre1DC_iFctPostIndex1D]; rw [fctPre2D_apply]
  change _ = (backwardDCT2D vHat k l : ℂ)
  have hcx (i' : Fin Nx) :
      Complex.cos (Real.pi * ((2 * (k.1 : ℂ) + 1) * (i'.1 : ℂ)) / (2 * (Nx : ℂ))) =
        (Real.cos (Real.pi * ((2 * (k.1 : ℝ) + 1) * (i'.1 : ℝ)) / (2 * (Nx : ℝ))) : ℂ) := by
    rw [Complex.ofReal_cos]; congr 1; push_cast; ring
  have hcy (j' : Fin Ny) :
      Complex.cos (Real.pi * ((2 * (l.1 : ℂ) + 1) * (j'.1 : ℂ)) / (2 * (Ny : ℂ))) =
        (Real.cos (Real.pi * ((2 * (l.1 : ℝ) + 1) * (j'.1 : ℝ)) / (2 * (Ny : ℝ))) : ℂ) := by
    rw [Complex.ofReal_cos]; congr 1; push_cast; ring
  simp_rw [hcx, hcy]; rw [backwardDCT2D_apply]; push_cast
  simp only [Finset.mul_sum, div_eq_mul_inv, mul_inv]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The intermediate array `w = backwardDFT2D (iFctPre2D vHat)` in `iFCT` has zero imaginary
part at every grid node `(i, j)` when `Nx, Ny > 0`. -/
theorem im_backwardDFT2D_iFctPre2D_eq_zero {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (vHat : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    (backwardDFT2D (iFctPre2D vHat) i j).im = 0 := by
  rw [backwardDFT2D_iFctPre2D_eq_ofReal, Complex.ofReal_im]

/-- Three-phase Makhoul 2D backward Fast Cosine Transform `iFCT`. -/
noncomputable def iFct2D {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  iFctPost2D (fun a b ↦ (backwardDFT2D (iFctPre2D vHat) a b).re) i j
theorem iFct2D_def {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ) : iFct2D vHat = fun i j ↦
    iFctPost2D (fun a b ↦ (backwardDFT2D (iFctPre2D vHat) a b).re) i j := by rfl
@[simp, grind =] theorem iFct2D_apply {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) :
    iFct2D vHat i j = iFctPost2D (fun a b ↦ (backwardDFT2D (iFctPre2D vHat) a b).re) i j := by rfl

/-- Makhoul's three-phase 2D `iFct2D` computes the exact backward 2D Type-II Discrete Cosine
Transform `backwardDCT2D` for all grid dimensions `Nx Ny : ℕ`. -/
theorem iFct2D_eq_backwardDCT2D {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ) :
    iFct2D vHat = backwardDCT2D vHat := by
  ext i j
  have : NeZero Nx := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
  have : NeZero Ny := ⟨(Nat.zero_lt_of_lt j.isLt).ne'⟩
  rw [iFct2D_apply,
    show (fun a b ↦ (backwardDFT2D (iFctPre2D vHat) a b).re) = fctPre2D (backwardDCT2D vHat) from
      funext fun a ↦ funext fun b ↦ by rw [backwardDFT2D_iFctPre2D_eq_ofReal, Complex.ofReal_re],
    iFctPost2D_fctPre2D]

/-- Left inverse identity `iFct2D (fct2D v) = v` when `Nx, Ny > 0`. -/
@[simp] theorem iFct2D_fct2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (v : Fin Nx → Fin Ny → ℝ) :
    iFct2D (fct2D v) = v := by
  rw [fct2D_eq_forwardDCT2D, iFct2D_eq_backwardDCT2D, backwardDCT2D_forwardDCT2D]

/-- Right inverse identity `fct2D (iFct2D vHat) = vHat` when `Nx, Ny > 0`. -/
@[simp] theorem fct2D_iFct2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (vHat : Fin Nx → Fin Ny → ℝ) :
    fct2D (iFct2D vHat) = vHat := by
  rw [iFct2D_eq_backwardDCT2D, fct2D_eq_forwardDCT2D, forwardDCT2D_backwardDCT2D]

/-! ### 5. Conjugate Symmetry and the FCT Preconditioner Solver -/

/-- Modular frequency reflection `(N - i') mod N` on `Fin N` (`0` at `0`, `N - i'` otherwise). -/
def dftNegIndex {N : ℕ} (i' : Fin N) : Fin N :=
  if h : i'.1 = 0 then i' else ⟨N - i'.1, by omega⟩
theorem dftNegIndex_def {N : ℕ} :
    dftNegIndex (N := N) = fun i' ↦ if h : i'.1 = 0 then i' else ⟨N - i'.1, by omega⟩ := by rfl
@[simp, grind =] theorem dftNegIndex_apply {N : ℕ} (i' : Fin N) :
    dftNegIndex i' = if h : i'.1 = 0 then i' else ⟨N - i'.1, by omega⟩ := by rfl

/-- `dftNegIndex` is an involution on `Fin N` (`dftNegIndex (dftNegIndex i') = i'`). -/
theorem dftNegIndex_dftNegIndex {N : ℕ} (i' : Fin N) :
    dftNegIndex (dftNegIndex i') = i' := by
  by_cases h : i'.1 = 0
  · simp [dftNegIndex_apply, h]
  · have hne : N - i'.1 ≠ 0 := by omega
    ext; simp [dftNegIndex_apply, h, hne]; omega

private lemma conj_exp_dftNegIndex {N : ℕ} (i i' : Fin N) :
    starRingEnd ℂ (Complex.exp (-2 * Complex.I * Real.pi *
      ((i.1 : ℂ) * ((dftNegIndex i').1 : ℂ) / (N : ℂ)))) =
    Complex.exp (-2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ))) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i.isLt).ne'
  rw [← Complex.exp_conj, show starRingEnd ℂ (-2 * Complex.I * Real.pi *
      ((i.1 : ℂ) * ((dftNegIndex i').1 : ℂ) / (N : ℂ))) =
    2 * Complex.I * Real.pi * ((i.1 : ℂ) * ((dftNegIndex i').1 : ℂ) / (N : ℂ)) by
    simp only [map_mul, map_div₀, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_natCast]; ring, dftNegIndex_apply]
  by_cases hi' : i'.1 = 0
  · simp [hi']
  · simp only [hi', ↓reduceDIte]
    have harg : 2 * Complex.I * Real.pi * ((i.1 : ℂ) * ((N - i'.1 : ℕ) : ℂ) / (N : ℂ)) =
        ((i.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (-2 * Complex.I * Real.pi * ((i.1 : ℂ) * (i'.1 : ℂ) / (N : ℂ))) := by
      rw [Nat.cast_sub i'.isLt.le]; push_cast; field_simp [hN]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Hermitian conjugate symmetry of `forwardDFT2D` applied to any real 2D array `w`. -/
theorem forwardDFT2D_ofReal_conjSymm {Nx Ny : ℕ} (w : Fin Nx → Fin Ny → ℝ)
    (i' : Fin Nx) (j' : Fin Ny) :
    forwardDFT2D (fun i j ↦ (w i j : ℂ)) i' j' =
      starRingEnd ℂ
        (forwardDFT2D (fun i j ↦ (w i j : ℂ)) (dftNegIndex i') (dftNegIndex j')) := by
  rw [forwardDFT2D_apply, forwardDFT2D_apply, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit (a : Fin Nx) (b : Fin Ny) :
      Complex.exp (-2 * Complex.I * Real.pi *
        ((i.1 : ℂ) * (a.1 : ℂ) / (Nx : ℂ) + (j.1 : ℂ) * (b.1 : ℂ) / (Ny : ℂ))) =
      Complex.exp (-2 * Complex.I * Real.pi * ((i.1 : ℂ) * (a.1 : ℂ) / (Nx : ℂ))) *
        Complex.exp (-2 * Complex.I * Real.pi * ((j.1 : ℂ) * (b.1 : ℂ) / (Ny : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hsplit i' j', hsplit (dftNegIndex i') (dftNegIndex j'), map_mul, map_mul,
    Complex.conj_ofReal, conj_exp_dftNegIndex, conj_exp_dftNegIndex]

/-- Conjugate symmetry of the intermediate DFT array `\hat{w}` in `fct2D` for all modes. -/
theorem fct_wHat_conjSymm {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ) (i' : Fin Nx) (j' : Fin Ny) :
    forwardDFT2D (fun i j ↦ (fctPre2D v i j : ℂ)) i' j' =
      starRingEnd ℂ
        (forwardDFT2D (fun i j ↦ (fctPre2D v i j : ℂ)) (dftNegIndex i') (dftNegIndex j')) := by
  exact forwardDFT2D_ofReal_conjSymm (fctPre2D v) i' j'

/-- Upper-half `y`-mode conjugate symmetry of `\hat{w}` in `fct2D` for `Ny / 2 < j'` (valid for
all `i' : Fin Nx`, using `dftNegIndex i'` to include `i' = 0`). -/
theorem fct_wHat_conjSymm_of_half_lt {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ)
    (i' : Fin Nx) {j' : Fin Ny} (hj' : Ny / 2 < j'.1) :
    forwardDFT2D (fun i j ↦ (fctPre2D v i j : ℂ)) i' j' =
      starRingEnd ℂ (forwardDFT2D (fun i j ↦ (fctPre2D v i j : ℂ))
        (dftNegIndex i') ⟨Ny - j'.1, by omega⟩) := by
  have hj0 : j'.1 ≠ 0 := by omega
  have hjneg : dftNegIndex j' = ⟨Ny - j'.1, by omega⟩ := by simp [dftNegIndex_apply, hj0]
  rw [← hjneg]; exact fct_wHat_conjSymm v i' j'

/-- Literal upper-half conjugate symmetry `\hat{w}_{i',j'} = \overline{\hat{w}_{Nx-i', Ny-j'}}`
in `fct2D` when `i' ≠ 0` and `Ny / 2 < j'`. -/
theorem fct_wHat_conjSymm_of_ne_zero {Nx Ny : ℕ} (v : Fin Nx → Fin Ny → ℝ)
    {i' : Fin Nx} {j' : Fin Ny} (hi' : i'.1 ≠ 0) (hj' : Ny / 2 < j'.1) :
    forwardDFT2D (fun i j ↦ (fctPre2D v i j : ℂ)) i' j' =
      starRingEnd ℂ (forwardDFT2D (fun i j ↦ (fctPre2D v i j : ℂ))
        ⟨Nx - i'.1, by omega⟩ ⟨Ny - j'.1, by omega⟩) := by
  have hineg : dftNegIndex i' = ⟨Nx - i'.1, by omega⟩ := by simp [dftNegIndex_apply, hi']
  rw [← hineg]; exact fct_wHat_conjSymm_of_half_lt v i' hj'

/-- Conjugate symmetry of `iFctPre2D vHat` when `Nx, Ny > 0`, deduced from realness of
`backwardDFT2D (iFctPre2D vHat)` and exact 2D DFT inversion. -/
theorem iFctPre2D_conjSymm {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (vHat : Fin Nx → Fin Ny → ℝ) (i' : Fin Nx) (j' : Fin Ny) :
    iFctPre2D vHat i' j' =
      starRingEnd ℂ (iFctPre2D vHat (dftNegIndex i') (dftNegIndex j')) := by
  let w : Fin Nx → Fin Ny → ℝ := fun i j ↦ (backwardDFT2D (iFctPre2D vHat) i j).re
  have hw : (fun i j ↦ (w i j : ℂ)) = backwardDFT2D (iFctPre2D vHat) := funext fun i ↦
    funext fun j ↦ Complex.ext (Complex.ofReal_re _)
      ((Complex.ofReal_im _).trans (im_backwardDFT2D_iFctPre2D_eq_zero vHat i j).symm)
  have hinv : forwardDFT2D (fun i j ↦ (w i j : ℂ)) = iFctPre2D vHat := by
    rw [hw, forwardDFT2D_backwardDFT2D]
  simpa only [hinv] using forwardDFT2D_ofReal_conjSymm w i' j'

/-- Literal upper-half conjugate symmetry `\hat{w}_{i',j'} = \overline{\hat{w}_{Nx-i', Ny-j'}}`
for `iFctPre2D vHat` when `i' ≠ 0` and `Ny / 2 < j'`. -/
theorem iFctPre2D_conjSymm_of_ne_zero {Nx Ny : ℕ} (vHat : Fin Nx → Fin Ny → ℝ)
    {i' : Fin Nx} {j' : Fin Ny} (hi' : i'.1 ≠ 0) (hj' : Ny / 2 < j'.1) :
    iFctPre2D vHat i' j' =
      starRingEnd ℂ (iFctPre2D vHat ⟨Nx - i'.1, by omega⟩ ⟨Ny - j'.1, by omega⟩) := by
  have : NeZero Nx := ⟨(Nat.zero_lt_of_lt i'.isLt).ne'⟩
  have : NeZero Ny := ⟨(Nat.zero_lt_of_lt j'.isLt).ne'⟩
  have hj0 : j'.1 ≠ 0 := by omega
  have hineg : dftNegIndex i' = ⟨Nx - i'.1, by omega⟩ := by simp [dftNegIndex_apply, hi']
  have hjneg : dftNegIndex j' = ⟨Ny - j'.1, by omega⟩ := by simp [dftNegIndex_apply, hj0]
  rw [← hineg, ← hjneg]; exact iFctPre2D_conjSymm vHat i' j'

/-- Slicewise forward 2D FCT along `(x, y)` for each fixed `z`-level `k` on `GridIndex`. -/
noncomputable def fct2DSlices {Nx Ny Nz : ℕ}
    (z : GridIndex Nx Ny Nz → ℝ) (p : GridIndex Nx Ny Nz) : ℝ :=
  fct2D (fun i j ↦ z (i, j, p.2.2)) p.1 p.2.1
theorem fct2DSlices_def {Nx Ny Nz : ℕ} (z : GridIndex Nx Ny Nz → ℝ) :
    fct2DSlices z = fun p ↦ fct2D (fun i j ↦ z (i, j, p.2.2)) p.1 p.2.1 := by rfl
@[simp, grind =] theorem fct2DSlices_apply {Nx Ny Nz : ℕ} (z : GridIndex Nx Ny Nz → ℝ)
    (i' : Fin Nx) (j' : Fin Ny) (k : Fin Nz) :
    fct2DSlices z (i', j', k) = fct2D (fun i j ↦ z (i, j, k)) i' j' := by rfl

/-- `fct2DSlices` is identically equal to `forwardDCT2DSlices`. -/
theorem fct2DSlices_eq_forwardDCT2DSlices {Nx Ny Nz : ℕ} (z : GridIndex Nx Ny Nz → ℝ) :
    fct2DSlices z = forwardDCT2DSlices z := by
  ext ⟨i', j', k⟩; rw [fct2DSlices_apply, forwardDCT2DSlices_apply, fct2D_eq_forwardDCT2D]

/-- Slicewise backward 2D iFCT along `(x, y)` for each fixed `z`-level `k` on `GridIndex`. -/
noncomputable def iFct2DSlices {Nx Ny Nz : ℕ}
    (zHat : GridIndex Nx Ny Nz → ℝ) (p : GridIndex Nx Ny Nz) : ℝ :=
  iFct2D (fun i' j' ↦ zHat (i', j', p.2.2)) p.1 p.2.1
theorem iFct2DSlices_def {Nx Ny Nz : ℕ} (zHat : GridIndex Nx Ny Nz → ℝ) :
    iFct2DSlices zHat = fun p ↦ iFct2D (fun i' j' ↦ zHat (i', j', p.2.2)) p.1 p.2.1 := by rfl
@[simp, grind =] theorem iFct2DSlices_apply {Nx Ny Nz : ℕ} (zHat : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    iFct2DSlices zHat (i, j, k) = iFct2D (fun i' j' ↦ zHat (i', j', k)) i j := by rfl

/-- `iFct2DSlices` is identically equal to `backwardDCT2DSlices`. -/
theorem iFct2DSlices_eq_backwardDCT2DSlices {Nx Ny Nz : ℕ} (zHat : GridIndex Nx Ny Nz → ℝ) :
    iFct2DSlices zHat = backwardDCT2DSlices zHat := by
  ext ⟨i, j, k⟩; rw [iFct2DSlices_apply, backwardDCT2DSlices_apply, iFct2D_eq_backwardDCT2D]

/-- Three-step FCT-accelerated preconditioner solver replacing horizontal 2D DCTs with
Makhoul's FFT-based `fct2DSlices` and `iFct2DSlices`. -/
noncomputable def solveRefPreconditionerFCT {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (r : GridIndex Nx Ny Nz → ℝ) (p : GridIndex Nx Ny Nz) : ℝ :=
  iFct2DSlices (fun q ↦ ((refTridiagFiber Nx Ny Nz ref q.1 q.2.1)⁻¹ *ᵥ
    zFiber (fct2DSlices r) q.1 q.2.1) q.2.2) p
theorem solveRefPreconditionerFCT_def {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (r : GridIndex Nx Ny Nz → ℝ) :
    solveRefPreconditionerFCT ref r = fun p ↦
      iFct2DSlices (fun q ↦ ((refTridiagFiber Nx Ny Nz ref q.1 q.2.1)⁻¹ *ᵥ
        zFiber (fct2DSlices r) q.1 q.2.1) q.2.2) p := by rfl
@[simp, grind =] theorem solveRefPreconditionerFCT_apply {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (r : GridIndex Nx Ny Nz → ℝ)
    (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    solveRefPreconditionerFCT ref r (i, j, k) =
      iFct2DSlices (fun q ↦ ((refTridiagFiber Nx Ny Nz ref q.1 q.2.1)⁻¹ *ᵥ
        zFiber (fct2DSlices r) q.1 q.2.1) q.2.2) (i, j, k) := by rfl

/-- The FCT-based preconditioner solver `solveRefPreconditionerFCT` equals
`solveRefPreconditioner` identically on every grid. -/
theorem solveRefPreconditionerFCT_eq_solveRefPreconditioner {Nx Ny Nz : ℕ}
    (ref : HomogeneousReference) (r : GridIndex Nx Ny Nz → ℝ) :
    solveRefPreconditionerFCT ref r = solveRefPreconditioner ref r := by
  rw [solveRefPreconditionerFCT_def, solveRefPreconditioner_def, fct2DSlices_eq_forwardDCT2DSlices]
  exact iFct2DSlices_eq_backwardDCT2DSlices _

/-- Exactness specification of `solveRefPreconditionerFCT` for any positive reference medium. -/
theorem solveRefPreconditionerFCT_spec {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Ny]
    {ref : HomogeneousReference} (href : ref.IsPositive) (r : GridIndex Nx Ny Nz → ℝ) :
    refMatrix Nx Ny Nz ref *ᵥ solveRefPreconditionerFCT ref r = r ∧
      solveRefPreconditionerFCT ref r = (refMatrix Nx Ny Nz ref)⁻¹ *ᵥ r := by
  rw [solveRefPreconditionerFCT_eq_solveRefPreconditioner]
  exact solveRefPreconditioner_spec href r

end Papers.arxiv_2404_02433
