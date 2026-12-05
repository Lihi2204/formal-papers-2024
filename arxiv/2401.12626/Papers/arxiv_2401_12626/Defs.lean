module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Yannick De
   Bruijn, Ping Liu, Clemens Thalhammer, "Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz
   matrices and the topological origin of the non-Hermitian skin effect", arXiv:2401.12626 (v1),
   https://arxiv.org/abs/2401.12626. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import PaperLib.Analysis.Toeplitz.BlockOperator
public import PaperLib.Analysis.Toeplitz.LoopWinding

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Hardy.Basic
import TauCeti.Analysis.Fourier.Hardy.Toeplitz
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions for Tridiagonal $k$-Toeplitz Operators and Matrices

Core definitions and coordinate bridges for Ammari--Barandun--De Bruijn--Liu--Thalhammer,
*Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz matrices and the topological origin of the
non-Hermitian skin effect* (`arXiv:2401.12626v1`):

- **Block matrices and leading principal minor**: `blockA0`, `blockAMinus1`, `blockAPlus1`, and
  `leadingMinorB0`.
- **Tridiagonal $k$-Toeplitz symbol**: `tridiagSymbol` on `ℂ`, `tridiagSymbolCircle` on
  `UnitAddCircle`, and `tridiagSymbolScaledCircle` on the scaled circle `|z| = r`, together with
  entrywise formulas for `k = 1` and `2 ≤ k`, spectral shifts, and conjugate-transpose symmetry.
- **Infinite $k$-Toeplitz, perturbed $k$-Toeplitz, and $k$-Laurent operators**: `tridiagCoeff`,
  `tridiagHardyOp`, `tridiagToeplitzOp`, `perturbedTridiagToeplitzOp`, `tridiagLaurentCircleOp`,
  and `tridiagLaurentOp`, with proved coordinate action recurrences on `ℓ²(ℕ, ℂ)` and `ℓ²(ℤ, ℂ)`,
  matrix-entry identification on `lp.single`, and rank-one compactness/Fredholm invariance of the
  `(0, 0)` boundary perturbation.
- **Finite tridiagonal $k$-Toeplitz and perturbed matrices**: `tridiagToeplitzMatrix` and
  `perturbedTridiagMatrix`.
- **Spectral, winding, and pseudospectral sets**: `sigmaDet`, `sigmaWind`, `omegaLower`,
  `omegaUpper`, and `closedPseudospectrum`.

## Main declarations

- `Papers.arxiv_2401_12626.blockA0`, `Papers.arxiv_2401_12626.blockAMinus1`,
  `Papers.arxiv_2401_12626.blockAPlus1`, `Papers.arxiv_2401_12626.leadingMinorB0`.
- `Papers.arxiv_2401_12626.tridiagSymbol`, `Papers.arxiv_2401_12626.tridiagSymbolCircle`,
  `Papers.arxiv_2401_12626.tridiagSymbolScaledCircle`,
  `Papers.arxiv_2401_12626.conjTranspose_tridiagSymbolCircle`.
- `Papers.arxiv_2401_12626.tridiagCoeff`, `Papers.arxiv_2401_12626.tridiagHardyOp`,
  `Papers.arxiv_2401_12626.tridiagToeplitzOp`,
  `Papers.arxiv_2401_12626.tridiagToeplitzOp_apply_zero`,
  `Papers.arxiv_2401_12626.tridiagToeplitzOp_apply_succ`,
  `Papers.arxiv_2401_12626.tridiagToeplitzOp_single_apply`,
  `Papers.arxiv_2401_12626.inner_single_tridiagToeplitzOp_single`.
- `Papers.arxiv_2401_12626.perturbedTridiagToeplitzOp`,
  `Papers.arxiv_2401_12626.hasFiniteRange_perturbedTridiagToeplitzOp_sub`,
  `Papers.arxiv_2401_12626.isCompactOperator_perturbedTridiagToeplitzOp_sub`,
  `Papers.arxiv_2401_12626.essentialSpectrum_perturbedTridiagToeplitzOp`.
- `Papers.arxiv_2401_12626.tridiagLaurentCircleOp`,
  `Papers.arxiv_2401_12626.tridiagLaurentOp`,
  `Papers.arxiv_2401_12626.tridiagLaurentOp_apply`.
- `Papers.arxiv_2401_12626.tridiagToeplitzMatrix`,
  `Papers.arxiv_2401_12626.perturbedTridiagMatrix`.
- `Papers.arxiv_2401_12626.sigmaDet`, `Papers.arxiv_2401_12626.sigmaWind`,
  `Papers.arxiv_2401_12626.omegaLower`, `Papers.arxiv_2401_12626.omegaUpper`,
  `Papers.arxiv_2401_12626.closedPseudospectrum`.

## Source correspondence

Corresponds to `arXiv:2401.12626v1`:
- `spectrum_tridiag.tex` `\label{equ:tridiagonalktoeplitzop1}`, `\label{eq: symbol tridiagonal
  operator}`: `blockA0`,
  `blockAMinus1`, `blockAPlus1`, `leadingMinorB0`, `tridiagSymbol`, `tridiagSymbolCircle`,
  `tridiagCoeff`, `tridiagHardyOp`, `tridiagToeplitzOp`.
- `spectrum_tridiag.tex` `\label{equ:detspectraformula1}`,
  `\label{equ:tridiagonalklaurentop2}`: `sigmaDet`, `sigmaWind`, `tridiagLaurentCircleOp`,
  `tridiagLaurentOp`.
- `Pseudo_spectra.tex` `\label{def: pseudospectrum}`,
  `\label{eq: omega^r}`: `tridiagToeplitzMatrix`, `tridiagSymbolScaledCircle`, `omegaLower`,
  `omegaUpper`, `closedPseudospectrum`.
- `Topological_origin.tex` `\label{eq: k-capacitance matrix nk+1}` and `T^a(f)`:
  `perturbedTridiagMatrix`, `perturbedTridiagToeplitzOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2401_12626

/-! ### 1. Block Matrices $A_0, A_{-1}, A_1$ and Leading Principal Submatrix $B_0$ -/

/-- The diagonal `(k × k)` tridiagonal block `A₀` of a tridiagonal `k`-Toeplitz operator with
0-indexed periodic entries `a, b, c : Fin k → ℂ`. -/
def blockA0 {k : ℕ} (a b c : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then a i
    else if i.1 + 1 = j.1 then b i
    else if j.1 + 1 = i.1 then c j
    else 0

/-- Definitional expansion of `blockA0`. -/
theorem blockA0_def {k : ℕ} (a b c : Fin k → ℂ) :
    blockA0 a b c =
      Matrix.of fun i j ↦
        if i.1 = j.1 then a i
        else if i.1 + 1 = j.1 then b i
        else if j.1 + 1 = i.1 then c j
        else 0 := (rfl)

@[simp] theorem blockA0_apply {k : ℕ} (a b c : Fin k → ℂ) (i j : Fin k) :
    blockA0 a b c i j =
      if i.1 = j.1 then a i
      else if i.1 + 1 = j.1 then b i
      else if j.1 + 1 = i.1 then c j
      else 0 := (rfl)

/-- The superdiagonal coupling block `A_{-1}` of a tridiagonal `k`-Toeplitz operator, having
`b ⟨k - 1, _⟩` at entry `(k - 1, 0)` and `0` elsewhere. -/
def blockAMinus1 {k : ℕ} (hk : 0 < k) (b : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = k - 1 ∧ j.1 = 0 then b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ else 0

/-- Definitional expansion of `blockAMinus1`. -/
theorem blockAMinus1_def {k : ℕ} (hk : 0 < k) (b : Fin k → ℂ) :
    blockAMinus1 hk b =
      Matrix.of fun i j ↦
        if i.1 = k - 1 ∧ j.1 = 0 then b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ else 0 := (rfl)

@[simp] theorem blockAMinus1_apply {k : ℕ} (hk : 0 < k) (b : Fin k → ℂ) (i j : Fin k) :
    blockAMinus1 hk b i j =
      if i.1 = k - 1 ∧ j.1 = 0 then b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ else 0 := (rfl)

/-- The subdiagonal coupling block `A₁` of a tridiagonal `k`-Toeplitz operator, having
`c ⟨k - 1, _⟩` at entry `(0, k - 1)` and `0` elsewhere. -/
def blockAPlus1 {k : ℕ} (hk : 0 < k) (c : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = k - 1 then c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ else 0

/-- Definitional expansion of `blockAPlus1`. -/
theorem blockAPlus1_def {k : ℕ} (hk : 0 < k) (c : Fin k → ℂ) :
    blockAPlus1 hk c =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = k - 1 then c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ else 0 := (rfl)

@[simp] theorem blockAPlus1_apply {k : ℕ} (hk : 0 < k) (c : Fin k → ℂ) (i j : Fin k) :
    blockAPlus1 hk c i j =
      if i.1 = 0 ∧ j.1 = k - 1 then c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ else 0 := (rfl)

/-- The leading `(k - 1) × (k - 1)` principal submatrix `B₀` of `blockA0 a b c`. -/
def leadingMinorB0 {k : ℕ} (a b c : Fin k → ℂ) : Matrix (Fin (k - 1)) (Fin (k - 1)) ℂ :=
  Matrix.of fun i j ↦
    blockA0 a b c ⟨i.1, by omega⟩ ⟨j.1, by omega⟩

/-- Definitional expansion of `leadingMinorB0`. -/
theorem leadingMinorB0_def {k : ℕ} (a b c : Fin k → ℂ) :
    leadingMinorB0 a b c =
      Matrix.of fun i j ↦ blockA0 a b c ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := (rfl)

@[simp] theorem leadingMinorB0_apply {k : ℕ} (a b c : Fin k → ℂ) (i j : Fin (k - 1)) :
    leadingMinorB0 a b c i j = blockA0 a b c ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := (rfl)

/-- Shifting the diagonal entries `a` by `-μ` shifts `blockA0` by `-μ • 1`. -/
theorem blockA0_sub_const {k : ℕ} (a b c : Fin k → ℂ) (μ : ℂ) :
    blockA0 (fun i ↦ a i - μ) b c = blockA0 a b c - μ • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext i j
  simp only [blockA0_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · have hval : i.1 ≠ j.1 := fun h' ↦ h (Fin.ext h')
    simp [h, hval]

/-- Conjugate transpose of `blockA0 a b c` swaps `b` and `c` with entrywise complex conjugation. -/
theorem conjTranspose_blockA0 {k : ℕ} (a b c : Fin k → ℂ) :
    (blockA0 a b c)ᴴ = blockA0 (star ∘ a) (star ∘ c) (star ∘ b) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, blockA0_apply, Function.comp_apply]
  by_cases hij : i.1 = j.1
  · have hEq : i = j := Fin.ext hij
    subst hEq
    simp
  · have hji : j.1 ≠ i.1 := Ne.symm hij
    by_cases h1 : i.1 + 1 = j.1
    · have h2 : ¬ j.1 + 1 = i.1 := by omega
      simp [hij, hji, h1, h2]
    · by_cases h2 : j.1 + 1 = i.1
      · simp [hij, hji, h1, h2]
      · simp [hij, hji, h1, h2]

/-- Conjugate transpose of `blockAMinus1 hk b` is `blockAPlus1 hk (star ∘ b)`. -/
theorem conjTranspose_blockAMinus1 {k : ℕ} (hk : 0 < k) (b : Fin k → ℂ) :
    (blockAMinus1 hk b)ᴴ = blockAPlus1 hk (star ∘ b) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, blockAMinus1_apply, blockAPlus1_apply,
    Function.comp_apply]
  by_cases h : i.1 = 0 ∧ j.1 = k - 1
  · simp [h.1, h.2]
  · have h' : ¬ (j.1 = k - 1 ∧ i.1 = 0) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    simp [h, h']

/-- Conjugate transpose of `blockAPlus1 hk c` is `blockAMinus1 hk (star ∘ c)`. -/
theorem conjTranspose_blockAPlus1 {k : ℕ} (hk : 0 < k) (c : Fin k → ℂ) :
    (blockAPlus1 hk c)ᴴ = blockAMinus1 hk (star ∘ c) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, blockAPlus1_apply, blockAMinus1_apply,
    Function.comp_apply]
  by_cases h : i.1 = k - 1 ∧ j.1 = 0
  · simp [h.1, h.2]
  · have h' : ¬ (j.1 = 0 ∧ i.1 = k - 1) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    simp [h, h']

/-! ### 2. Tridiagonal Symbol on `ℂ`, `UnitAddCircle`, and Scaled Circles `|z| = r` -/

/-- The algebraic matrix symbol `f(z) = z⁻¹ A_{-1} + A₀ + z A₁` of a tridiagonal `k`-Toeplitz
operator for all `k ≥ 1`. -/
def tridiagSymbol {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (z : ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  z⁻¹ • blockAMinus1 hk b + blockA0 a b c + z • blockAPlus1 hk c

/-- Definitional expansion of `tridiagSymbol`. -/
theorem tridiagSymbol_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (z : ℂ) :
    tridiagSymbol hk a b c z =
      z⁻¹ • blockAMinus1 hk b + blockA0 a b c + z • blockAPlus1 hk c := (rfl)

/-- Explicit `(0, 0)` entry of `tridiagSymbol` when `k = 1`: `b 0 * z⁻¹ + a 0 + c 0 * z`. -/
theorem tridiagSymbol_one_apply (a b c : Fin 1 → ℂ) (z : ℂ) :
    tridiagSymbol Nat.one_pos a b c z 0 0 = b 0 * z⁻¹ + a 0 + c 0 * z := by
  rw [tridiagSymbol_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, blockAMinus1_apply, blockA0_apply,
    blockAPlus1_apply, smul_eq_mul, Fin.val_zero, Nat.sub_self, and_self, ↓reduceIte]
  have h0 : (⟨0, Nat.sub_lt Nat.one_pos Nat.one_pos⟩ : Fin 1) = 0 := Fin.ext rfl
  rw [h0]
  ring

/-- Explicit entrywise formula for `tridiagSymbol` when `2 ≤ k`: diagonal `a i`, superdiagonal
`b i`, subdiagonal `c j`, top-right corner `+ z * c_{k - 1}`, and bottom-left corner
`+ z⁻¹ * b_{k - 1}` (which combine additively at `(0, 1)` and `(1, 0)` when `k = 2`). -/
theorem tridiagSymbol_apply_of_two_le {k : ℕ} (hk : 2 ≤ k) (a b c : Fin k → ℂ) (z : ℂ)
    (i j : Fin k) :
    tridiagSymbol (by omega : 0 < k) a b c z i j =
      (if i.1 = j.1 then a i
       else if i.1 + 1 = j.1 then b i
       else if j.1 + 1 = i.1 then c j
       else 0) +
      (if i.1 = 0 ∧ j.1 = k - 1 then z * c ⟨k - 1, by omega⟩ else 0) +
      (if i.1 = k - 1 ∧ j.1 = 0 then z⁻¹ * b ⟨k - 1, by omega⟩ else 0) := by
  rw [tridiagSymbol_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, blockAMinus1_apply, blockA0_apply,
    blockAPlus1_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Explicit entrywise formula for `tridiagSymbol` when `3 ≤ k`, where all five nonzero bands
and corners are pairwise disjoint. -/
theorem tridiagSymbol_apply_of_three_le {k : ℕ} (hk : 3 ≤ k) (a b c : Fin k → ℂ) (z : ℂ)
    (i j : Fin k) :
    tridiagSymbol (by omega : 0 < k) a b c z i j =
      if i.1 = j.1 then a i
      else if i.1 + 1 = j.1 then b i
      else if j.1 + 1 = i.1 then c j
      else if i.1 = 0 ∧ j.1 = k - 1 then z * c ⟨k - 1, by omega⟩
      else if i.1 = k - 1 ∧ j.1 = 0 then z⁻¹ * b ⟨k - 1, by omega⟩
      else 0 := by
  rw [tridiagSymbol_apply_of_two_le (by omega : 2 ≤ k)]
  split_ifs <;> first | omega | ring

/-- Shifting the diagonal entries `a` by `-μ` shifts `tridiagSymbol` by `-μ • 1`. -/
theorem tridiagSymbol_sub_const {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ z : ℂ) :
    tridiagSymbol hk (fun i ↦ a i - μ) b c z =
      tridiagSymbol hk a b c z - μ • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  rw [tridiagSymbol_def, tridiagSymbol_def, blockA0_sub_const]
  abel

private lemma fourier_one_ne_zero (t : UnitAddCircle) : fourier (T := 1) 1 t ≠ 0 :=
  TauCeti.fourier_apply_ne_zero (T := 1) 1 t

private lemma inv_fourier_one (t : UnitAddCircle) :
    (fourier (T := 1) 1 t)⁻¹ = fourier (T := 1) (-1) t := by
  have hmul : fourier (T := 1) (-1) t * fourier (T := 1) 1 t = 1 :=
    TauCeti.fourier_neg_mul_fourier (T := 1) 1 t
  exact inv_eq_of_mul_eq_one_left hmul

private lemma star_fourier_one (t : UnitAddCircle) :
    star (fourier (T := 1) 1 t) = (fourier (T := 1) 1 t)⁻¹ := by
  rw [inv_fourier_one, RCLike.star_def, ← fourier_neg]

private lemma star_inv_fourier_one (t : UnitAddCircle) :
    star (fourier (T := 1) 1 t)⁻¹ = fourier (T := 1) 1 t := by
  rw [star_inv₀, star_fourier_one, inv_inv]

/-- The continuous matrix symbol `t ↦ tridiagSymbol hk a b c (e^{2π i t})` on `UnitAddCircle`. -/
def tridiagSymbolCircle {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ) where
  toFun t := tridiagSymbol hk a b c (fourier (T := 1) 1 t)
  continuous_toFun := by
    have hinv : Continuous fun t : UnitAddCircle ↦ (fourier (T := 1) 1 t)⁻¹ :=
      (fourier (T := 1) 1).continuous.inv₀ fourier_one_ne_zero
    exact ((hinv.smul continuous_const).add continuous_const).add
      ((fourier (T := 1) 1).continuous.smul continuous_const)

/-- Definitional expansion of `tridiagSymbolCircle`. -/
theorem tridiagSymbolCircle_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    ⇑(tridiagSymbolCircle hk a b c) = fun t ↦ tridiagSymbol hk a b c (fourier (T := 1) 1 t) := (rfl)

@[simp] theorem tridiagSymbolCircle_apply {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (t : UnitAddCircle) :
    tridiagSymbolCircle hk a b c t = tridiagSymbol hk a b c (fourier (T := 1) 1 t) := (rfl)

/-- Shifting `a` by `-μ` shifts `tridiagSymbolCircle` by the constant matrix `μ • 1`. -/
theorem tridiagSymbolCircle_sub_const {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    tridiagSymbolCircle hk (fun i ↦ a i - μ) b c =
      tridiagSymbolCircle hk a b c - ContinuousMap.const UnitAddCircle (μ • 1) := by
  ext t i j
  change tridiagSymbol hk (fun r ↦ a r - μ) b c (fourier (T := 1) 1 t) i j =
    (tridiagSymbol hk a b c (fourier (T := 1) 1 t) - μ • 1) i j
  rw [tridiagSymbol_sub_const]

/-- Pointwise conjugate-transpose symmetry on the unit circle: taking `ᴴ` replaces `(a, b, c)` by
`(star ∘ a, star ∘ c, star ∘ b)`. -/
theorem conjTranspose_tridiagSymbolCircle {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (t : UnitAddCircle) :
    (tridiagSymbolCircle hk a b c t)ᴴ =
      tridiagSymbolCircle hk (star ∘ a) (star ∘ c) (star ∘ b) t := by
  rw [tridiagSymbolCircle_apply, tridiagSymbolCircle_apply, tridiagSymbol_def, tridiagSymbol_def]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, star_inv_fourier_one, star_fourier_one,
    conjTranspose_blockAMinus1, conjTranspose_blockA0, conjTranspose_blockAPlus1]
  abel

/-- Continuous matrix symbol on the scaled circle `|z| = r`, mapping `t ↦ f(r e^{2π i t})`. -/
def tridiagSymbolScaledCircle {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (r : ℝ) :
    C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ) where
  toFun t := tridiagSymbol hk a b c ((r : ℂ) * fourier (T := 1) 1 t)
  continuous_toFun := by
    by_cases hr : r = 0
    · subst hr
      simpa [tridiagSymbol] using
        (continuous_const : Continuous fun _ : UnitAddCircle ↦
          tridiagSymbol hk a b c 0)
    · have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      have hmul : Continuous fun t : UnitAddCircle ↦ (r : ℂ) * fourier (T := 1) 1 t :=
        continuous_const.mul (fourier (T := 1) 1).continuous
      have hne : ∀ t : UnitAddCircle, (r : ℂ) * fourier (T := 1) 1 t ≠ 0 := fun t ↦
        mul_ne_zero hrc (fourier_one_ne_zero t)
      exact ((hmul.inv₀ hne).smul continuous_const |>.add continuous_const).add
        (hmul.smul continuous_const)

/-- Definitional expansion of `tridiagSymbolScaledCircle`. -/
theorem tridiagSymbolScaledCircle_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (r : ℝ) :
    ⇑(tridiagSymbolScaledCircle hk a b c r) =
      fun t ↦ tridiagSymbol hk a b c ((r : ℂ) * fourier (T := 1) 1 t) := (rfl)

@[simp] theorem tridiagSymbolScaledCircle_apply {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (r : ℝ)
    (t : UnitAddCircle) :
    tridiagSymbolScaledCircle hk a b c r t =
      tridiagSymbol hk a b c ((r : ℂ) * fourier (T := 1) 1 t) := (rfl)

@[simp] theorem tridiagSymbolScaledCircle_one {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    tridiagSymbolScaledCircle hk a b c 1 = tridiagSymbolCircle hk a b c := by
  ext t i j
  simp

/-! ### 3. Infinite Tridiagonal $k$-Toeplitz, Perturbed $k$-Toeplitz, and $k$-Laurent Operators -/

/-- The `(i, j)` scalar matrix entry of the infinite (and truncated finite) tridiagonal
`k`-Toeplitz operator with 0-indexed periodic diagonals `a, b, c : Fin k → ℂ`. -/
def tridiagCoeff {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (i j : ℕ) : ℂ :=
  if i = j then a ⟨i % k, Nat.mod_lt i hk⟩
  else if i + 1 = j then b ⟨i % k, Nat.mod_lt i hk⟩
  else if j + 1 = i then c ⟨j % k, Nat.mod_lt j hk⟩
  else 0

/-- Definitional expansion of `tridiagCoeff`. -/
theorem tridiagCoeff_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (i j : ℕ) :
    tridiagCoeff hk a b c i j =
      if i = j then a ⟨i % k, Nat.mod_lt i hk⟩
      else if i + 1 = j then b ⟨i % k, Nat.mod_lt i hk⟩
      else if j + 1 = i then c ⟨j % k, Nat.mod_lt j hk⟩
      else 0 := (rfl)

@[simp] theorem tridiagCoeff_diag {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (i : ℕ) :
    tridiagCoeff hk a b c i i = a ⟨i % k, Nat.mod_lt i hk⟩ := by
  simp [tridiagCoeff_def]

@[simp] theorem tridiagCoeff_super {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (i : ℕ) :
    tridiagCoeff hk a b c i (i + 1) = b ⟨i % k, Nat.mod_lt i hk⟩ := by
  simp [tridiagCoeff_def]

@[simp] theorem tridiagCoeff_sub {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (j : ℕ) :
    tridiagCoeff hk a b c (j + 1) j = c ⟨j % k, Nat.mod_lt j hk⟩ := by
  have h2 : j + 1 + 1 ≠ j := by omega
  simp [tridiagCoeff_def, h2]

/-- The block Toeplitz operator `T(f)` on `Toeplitz.HardyVecSpace k` with symbol
`tridiagSymbolCircle hk a b c`. -/
def tridiagHardyOp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    Toeplitz.HardyVecSpace k →L[ℂ] Toeplitz.HardyVecSpace k :=
  Toeplitz.blockToeplitz (tridiagSymbolCircle hk a b c)

/-- Definitional expansion of `tridiagHardyOp`. -/
theorem tridiagHardyOp_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    tridiagHardyOp hk a b c = Toeplitz.blockToeplitz (tridiagSymbolCircle hk a b c) := (rfl)

/-- The infinite tridiagonal `k`-Toeplitz operator on `ℓ²(ℕ, ℂ)`, obtained by conjugating
`tridiagHardyOp hk a b c` with the interleaving unitary `Toeplitz.hardyVecEquivLp hk`. -/
def tridiagToeplitzOp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (Toeplitz.hardyVecEquivLp hk : Toeplitz.HardyVecSpace k →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∘L
    tridiagHardyOp hk a b c ∘L
    ((Toeplitz.hardyVecEquivLp hk).symm : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] Toeplitz.HardyVecSpace k)

/-- Definitional expansion of `tridiagToeplitzOp`. -/
theorem tridiagToeplitzOp_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    tridiagToeplitzOp hk a b c =
      (Toeplitz.hardyVecEquivLp hk : Toeplitz.HardyVecSpace k →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∘L
        tridiagHardyOp hk a b c ∘L
        ((Toeplitz.hardyVecEquivLp hk).symm :
          lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] Toeplitz.HardyVecSpace k) := (rfl)

private lemma toLp_tridiagSymbolCircle_eq {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (i j : Fin k) :
    Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) i j =
      blockAMinus1 hk b i j • fourierLp (T := 1) ∞ (-1) +
        Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) (blockA0 a b c i j) +
        blockAPlus1 hk c i j • fourierLp (T := 1) ∞ 1 := by
  let μ := AddCircle.haarAddCircle (T := 1)
  refine Lp.ext_iff.mpr ?_
  have h0 : ⇑(Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) i j) =ᵐ[μ]
      fun t ↦ tridiagSymbolCircle hk a b c t i j := by
    rw [Toeplitz.continuousMatrixToLinf_apply]
    exact ContinuousMap.coeFn_toLp (μ := μ) (𝕜 := ℂ) (p := ∞) _
  filter_upwards [h0,
    Lp.coeFn_add (blockAMinus1 hk b i j • fourierLp (T := 1) ∞ (-1) +
      Lp.const ∞ μ (blockA0 a b c i j)) (blockAPlus1 hk c i j • fourierLp (T := 1) ∞ 1),
    Lp.coeFn_add (blockAMinus1 hk b i j • fourierLp (T := 1) ∞ (-1))
      (Lp.const ∞ μ (blockA0 a b c i j)),
    Lp.coeFn_smul (blockAMinus1 hk b i j) (fourierLp (T := 1) ∞ (-1)),
    Lp.coeFn_smul (blockAPlus1 hk c i j) (fourierLp (T := 1) ∞ 1),
    Lp.coeFn_const ∞ μ (blockA0 a b c i j),
    coeFn_fourierLp (T := 1) ∞ (-1),
    coeFn_fourierLp (T := 1) ∞ 1] with t ht hadd1 hadd2 hsmul1 hsmul2 hconst hf1 hf2
  rw [ht, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hsmul1, hsmul2, Pi.smul_apply, Pi.smul_apply,
    hconst, hf1, hf2, tridiagSymbolCircle_apply, tridiagSymbol_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, inv_fourier_one,
    Function.const_apply]
  ring

private lemma hardyBasis_repr_toeplitz_entry {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (i j : Fin k) (g : TauCeti.HardySpace) (q : ℕ) :
    TauCeti.hardyBasis.repr
        (TauCeti.toeplitz (Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) i j) g)
        q =
      blockAMinus1 hk b i j * TauCeti.hardyBasis.repr g (q + 1) +
        blockA0 a b c i j * TauCeti.hardyBasis.repr g q +
        if q = 0 then 0 else blockAPlus1 hk c i j * TauCeti.hardyBasis.repr g (q - 1) := by
  rw [toLp_tridiagSymbolCircle_eq, map_add, map_add, map_smul, map_smul,
    add_apply, add_apply, smul_apply, smul_apply, map_add, map_add, map_smul, map_smul,
    lp.coeFn_add, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul,
    Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    TauCeti.toeplitz_const, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.hardyBasis_repr_toeplitz_apply, TauCeti.hardyBasis_repr_toeplitz_apply,
    TauCeti.fourierCoeff_fourierLp_smul, TauCeti.fourierCoeff_fourierLp_smul]
  have hplus :
      fourierCoeff (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ((q : ℤ) - (-1 : ℤ)) =
        TauCeti.hardyBasis.repr g (q + 1) := by
    rw [TauCeti.hardyBasis_repr, sub_neg_eq_add, Nat.cast_add, Nat.cast_one]
  rw [hplus]
  cases q with
  | zero =>
    have hneg : fourierCoeff (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ((0 : ℤ) - 1) = 0 :=
      TauCeti.HardySpace.fourierCoeff_eq_zero g (by omega)
    rw [Nat.cast_zero, hneg, mul_zero]
    simp
  | succ m =>
    have hprev :
        fourierCoeff (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (((m + 1 : ℕ) : ℤ) - 1) =
          TauCeti.hardyBasis.repr g m := by
      rw [TauCeti.hardyBasis_repr, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [hprev]
    simp

private lemma fourierBasis_repr_mul_entry {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (i j : Fin k) (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (q : ℤ) :
    (fourierBasis (T := 1)).repr
        (Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) i j • g) q =
      blockAMinus1 hk b i j * (fourierBasis (T := 1)).repr g (q + 1) +
        blockA0 a b c i j * (fourierBasis (T := 1)).repr g q +
        blockAPlus1 hk c i j * (fourierBasis (T := 1)).repr g (q - 1) := by
  rw [toLp_tridiagSymbolCircle_eq, ← Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_add, Lp.multiplicationOperator_add,
    Lp.multiplicationOperator_smul, Lp.multiplicationOperator_smul,
    Lp.multiplicationOperator_const,
    add_apply, add_apply, smul_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply,
    map_add, map_add, map_smul, map_smul, map_smul,
    lp.coeFn_add, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_smul,
    Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    fourierBasis_repr, fourierBasis_repr, fourierBasis_repr,
    TauCeti.fourierCoeff_fourierLp_smul, TauCeti.fourierCoeff_fourierLp_smul,
    ← fourierBasis_repr, ← fourierBasis_repr, ← fourierBasis_repr]
  simp [sub_neg_eq_add]

private lemma sum_blockAMinus1_mul {k : ℕ} (hk : 0 < k) (b : Fin k → ℂ) (r : Fin k)
    (v : Fin k → ℂ) :
    ∑ j : Fin k, blockAMinus1 hk b r j * v j =
      if r.1 = k - 1 then b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * v ⟨0, hk⟩ else 0 := by
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp [blockAMinus1_apply]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [blockAMinus1_apply, hj0]
  · simp

private lemma sum_blockAPlus1_mul {k : ℕ} (hk : 0 < k) (c : Fin k → ℂ) (r : Fin k)
    (v : Fin k → ℂ) :
    ∑ j : Fin k, blockAPlus1 hk c r j * v j =
      if r.1 = 0 then c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ *
        v ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
      else 0 := by
  rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩]
  · simp [blockAPlus1_apply]
  · intro j _ hj
    have hjk : j.1 ≠ k - 1 := fun h ↦ hj (Fin.ext h)
    simp [blockAPlus1_apply, hjk]
  · simp

private lemma sum_blockA0_mul {k : ℕ} (a b c : Fin k → ℂ) (r : Fin k) (v : ℕ → ℂ) :
    ∑ j : Fin k, blockA0 a b c r j * v j.1 =
      (if 0 < r.1 then
        c ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ * v (r.1 - 1)
      else 0) +
        a r * v r.1 +
        (if r.1 + 1 < k then b r * v (r.1 + 1) else 0) := by
  have hsplit : ∀ j : Fin k, blockA0 a b c r j * v j.1 =
      (if r.1 = j.1 then a r * v j.1 else 0) +
      (if r.1 + 1 = j.1 then b r * v j.1 else 0) +
      (if j.1 + 1 = r.1 then c j * v j.1 else 0) := by
    intro j
    rw [blockA0_apply]
    split_ifs <;> first | omega | ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag : (∑ j : Fin k, if r.1 = j.1 then a r * v j.1 else 0) = a r * v r.1 := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj
      have hval : r.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hval]
    · simp
  have hsuper : (∑ j : Fin k, if r.1 + 1 = j.1 then b r * v j.1 else 0) =
      if r.1 + 1 < k then b r * v (r.1 + 1) else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨r.1 + 1, h⟩]
      · simp
      · intro j _ hj
        have hval : r.1 + 1 ≠ j.1 := fun heq ↦ hj (Fin.ext heq.symm)
        simp [hval]
      · simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hval : r.1 + 1 ≠ j.1 := by omega
      simp [hval]
  have hsub : (∑ j : Fin k, if j.1 + 1 = r.1 then c j * v j.1 else 0) =
      if 0 < r.1 then
        c ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ * v (r.1 - 1)
      else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨r.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩]
      · simp [Nat.sub_add_cancel h]
      · intro j _ hj
        have hval : j.1 + 1 ≠ r.1 := fun heq ↦ hj (Fin.ext (show j.1 = r.1 - 1 by omega))
        simp [hval]
      · simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hval : j.1 + 1 ≠ r.1 := by omega
      simp [hval]
  rw [hdiag, hsuper, hsub]
  ring

private lemma mod_sub_one_lt {k : ℕ} (hk : 0 < k) (n : ℕ) : n % k - 1 < k :=
  lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt n hk)

private lemma tridiagToeplitzOp_apply_raw {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (tridiagToeplitzOp hk a b c x) n =
      (if n % k = k - 1 then
        b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x ((n / k + 1) * k)
      else 0) +
      ((if 0 < n % k then
        c ⟨n % k - 1, mod_sub_one_lt hk n⟩ * x (n / k * k + (n % k - 1))
      else 0) +
        a ⟨n % k, Nat.mod_lt n hk⟩ * x (n / k * k + n % k) +
        (if n % k + 1 < k then
          b ⟨n % k, Nat.mod_lt n hk⟩ * x (n / k * k + (n % k + 1))
        else 0)) +
      (if n / k = 0 then 0
      else if n % k = 0 then
        c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x ((n / k - 1) * k + (k - 1))
      else 0) := by
  let g : Toeplitz.HardyVecSpace k := (Toeplitz.hardyVecEquivLp hk).symm x
  let r : Fin k := ⟨n % k, Nat.mod_lt n hk⟩
  let q : ℕ := n / k
  have hact : (tridiagToeplitzOp hk a b c x) n =
      TauCeti.hardyBasis.repr (Toeplitz.blockToeplitz (tridiagSymbolCircle hk a b c) g r) q := by
    rw [tridiagToeplitzOp_def, tridiagHardyOp_def]
    exact Toeplitz.hardyVecEquivLp_apply hk
      (Toeplitz.blockToeplitz (tridiagSymbolCircle hk a b c) g) n
  rw [hact, Toeplitz.blockToeplitz_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
  have hentry : ∀ j : Fin k,
      TauCeti.hardyBasis.repr
        (TauCeti.toeplitz (Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) r j)
          (g j)) q =
      blockAMinus1 hk b r j * x ((q + 1) * k + j.1) +
        blockA0 a b c r j * x (q * k + j.1) +
        (if q = 0 then 0 else blockAPlus1 hk c r j * x ((q - 1) * k + j.1)) := by
    intro j
    rw [hardyBasis_repr_toeplitz_entry]
    dsimp only [g]
    rw [Toeplitz.hardyVecEquivLp_symm_apply, Toeplitz.hardyVecEquivLp_symm_apply]
    split_ifs with hq
    · rfl
    · rw [Toeplitz.hardyVecEquivLp_symm_apply]
  simp_rw [hentry, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin k, blockAMinus1 hk b r j * x ((q + 1) * k + j.1)) =
      if r.1 = k - 1 then b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x ((q + 1) * k) else 0 := by
    simpa [add_zero] using sum_blockAMinus1_mul hk b r (fun j ↦ x ((q + 1) * k + j.1))
  have h2 : (∑ j : Fin k, blockA0 a b c r j * x (q * k + j.1)) =
      (if 0 < r.1 then c ⟨r.1 - 1, mod_sub_one_lt hk n⟩ * x (q * k + (r.1 - 1)) else 0) +
        a r * x (q * k + r.1) +
        (if r.1 + 1 < k then b r * x (q * k + (r.1 + 1)) else 0) :=
    sum_blockA0_mul a b c r (fun m ↦ x (q * k + m))
  have h3 :
      (∑ j : Fin k, if q = 0 then (0 : ℂ) else blockAPlus1 hk c r j * x ((q - 1) * k + j.1)) =
        if q = 0 then 0
        else if r.1 = 0 then
          c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x ((q - 1) * k + (k - 1))
        else 0 := by
    by_cases hq : q = 0
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      simpa using sum_blockAPlus1_mul hk c r (fun j ↦ x ((q - 1) * k + j.1))
  rw [h1, h2, h3]

/-- Row-`0` action of `tridiagToeplitzOp` on `ℓ²(ℕ, ℂ)`:
`(T(f) x)_0 = a_0 x_0 + b_0 x_1`. -/
theorem tridiagToeplitzOp_apply_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (tridiagToeplitzOp hk a b c x) 0 = a ⟨0, hk⟩ * x 0 + b ⟨0, hk⟩ * x 1 := by
  rw [tridiagToeplitzOp_apply_raw]
  simp only [Nat.zero_mod, Nat.zero_div, ↓reduceIte, zero_mul, zero_add, lt_self_iff_false,
    add_zero]
  by_cases hk1 : k = 1
  · subst hk1; simp [add_comm]
  · have h1 : ¬ (0 : ℕ) = k - 1 := by omega
    have h2 : (1 : ℕ) < k := by omega
    simp [h1, h2]

/-- Row-`(m + 1)` recurrence of `tridiagToeplitzOp` on `ℓ²(ℕ, ℂ)`:
`(T(f) x)_{m + 1} = c_{m mod k} x_m + a_{(m + 1) mod k} x_{m + 1} + b_{(m + 1) mod k} x_{m + 2}`. -/
theorem tridiagToeplitzOp_apply_succ {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    (tridiagToeplitzOp hk a b c x) (m + 1) =
      c ⟨m % k, Nat.mod_lt m hk⟩ * x m +
        a ⟨(m + 1) % k, Nat.mod_lt (m + 1) hk⟩ * x (m + 1) +
        b ⟨(m + 1) % k, Nat.mod_lt (m + 1) hk⟩ * x (m + 2) := by
  rw [tridiagToeplitzOp_apply_raw]
  have hdivmod : (m + 1) / k * k + (m + 1) % k = m + 1 := by
    simpa [mul_comm] using Nat.div_add_mod (m + 1) k
  have hmod_lt : (m + 1) % k < k := Nat.mod_lt (m + 1) hk
  have hb_term :
      (if (m + 1) % k = k - 1 then
          b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x (((m + 1) / k + 1) * k)
        else 0) +
        (if (m + 1) % k + 1 < k then
          b ⟨(m + 1) % k, hmod_lt⟩ * x ((m + 1) / k * k + ((m + 1) % k + 1))
        else 0) =
      b ⟨(m + 1) % k, hmod_lt⟩ * x (m + 2) := by
    split_ifs with hlast hlt
    · exfalso; omega
    · have hidx : ((m + 1) / k + 1) * k = m + 2 := by rw [Nat.add_mul, one_mul]; omega
      have hfin : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) = ⟨(m + 1) % k, hmod_lt⟩ :=
        Fin.ext hlast.symm
      rw [add_zero, hidx, hfin]
    · have hidx : (m + 1) / k * k + ((m + 1) % k + 1) = m + 2 := by omega
      rw [zero_add, hidx]
    · exfalso; omega
  have hc_term :
      (if 0 < (m + 1) % k then
          c ⟨(m + 1) % k - 1, mod_sub_one_lt hk (m + 1)⟩ *
            x ((m + 1) / k * k + ((m + 1) % k - 1))
        else 0) +
        (if (m + 1) / k = 0 then 0
        else if (m + 1) % k = 0 then
          c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x (((m + 1) / k - 1) * k + (k - 1))
        else 0) =
      c ⟨m % k, Nat.mod_lt m hk⟩ * x m := by
    by_cases h0 : (m + 1) % k = 0
    · have hqpos : 0 < (m + 1) / k := by
        rcases Nat.eq_zero_or_pos ((m + 1) / k) with hq0 | hpos
        · exfalso; rw [hq0, zero_mul, h0] at hdivmod; omega
        · exact hpos
      have hidx : ((m + 1) / k - 1) * k + (k - 1) = m := by
        have hmul : ((m + 1) / k - 1) * k + k = (m + 1) / k * k := by
          calc ((m + 1) / k - 1) * k + k
              = (((m + 1) / k - 1) + 1) * k := by rw [Nat.add_mul, one_mul]
            _ = (m + 1) / k * k := by rw [Nat.sub_add_cancel hqpos]
        omega
      have hmmod : m % k = k - 1 := by
        have hdecomp : m = ((m + 1) / k - 1) * k + (k - 1) := hidx.symm
        conv_lhs => rw [hdecomp]
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hk Nat.one_pos)]
      have hfin : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) = ⟨m % k, Nat.mod_lt m hk⟩ :=
        Fin.ext hmmod.symm
      have hs1 : (if 0 < (m + 1) % k then
          c ⟨(m + 1) % k - 1, mod_sub_one_lt hk (m + 1)⟩ *
            x ((m + 1) / k * k + ((m + 1) % k - 1))
        else 0) = 0 := by simp [h0]
      have hs2 : (if (m + 1) / k = 0 then 0
        else if (m + 1) % k = 0 then
          c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x (((m + 1) / k - 1) * k + (k - 1))
        else 0) = c ⟨m % k, Nat.mod_lt m hk⟩ * x m := by
        simp [hqpos.ne', h0, hidx, hfin]
      rw [hs1, hs2, zero_add]
    · have hpos : 0 < (m + 1) % k := Nat.pos_of_ne_zero h0
      have hidx : (m + 1) / k * k + ((m + 1) % k - 1) = m := by omega
      have hmmod : m % k = (m + 1) % k - 1 := by
        have hdecomp : m = (m + 1) / k * k + ((m + 1) % k - 1) := hidx.symm
        conv_lhs => rw [hdecomp]
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hfin : (⟨(m + 1) % k - 1, mod_sub_one_lt hk (m + 1)⟩ : Fin k) =
          ⟨m % k, Nat.mod_lt m hk⟩ := Fin.ext hmmod.symm
      have hs1 : (if 0 < (m + 1) % k then
          c ⟨(m + 1) % k - 1, mod_sub_one_lt hk (m + 1)⟩ *
            x ((m + 1) / k * k + ((m + 1) % k - 1))
        else 0) = c ⟨m % k, Nat.mod_lt m hk⟩ * x m := by
        simp [hpos, hidx, hfin]
      have hs2 : (if (m + 1) / k = 0 then (0 : ℂ)
        else if (m + 1) % k = 0 then
          c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x (((m + 1) / k - 1) * k + (k - 1))
        else 0) = 0 := by
        by_cases hq : (m + 1) / k = 0 <;> simp [hq, h0]
      rw [hs1, hs2, add_zero]
  rw [hdivmod]
  linear_combination hb_term + hc_term

/-- Matrix-entry identification on standard basis vectors: the `i`-th coordinate of
`tridiagToeplitzOp hk a b c (lp.single 2 j 1)` equals `tridiagCoeff hk a b c i j`. -/
theorem tridiagToeplitzOp_single_apply {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (i j : ℕ) :
    (tridiagToeplitzOp hk a b c (lp.single 2 j 1)) i = tridiagCoeff hk a b c i j := by
  cases i with
  | zero =>
    rw [tridiagToeplitzOp_apply_zero, tridiagCoeff_def]
    simp only [lp.single_apply, Pi.single_apply]
    cases j with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ n => simp
  | succ m =>
    rw [tridiagToeplitzOp_apply_succ, tridiagCoeff_def]
    simp only [lp.single_apply, Pi.single_apply]
    by_cases h1 : m + 1 = j
    · subst h1
      split_ifs <;> first | omega | ring
    · by_cases h2 : m + 2 = j
      · subst h2
        split_ifs <;> first | omega | ring
      · by_cases h3 : m = j
        · subst h3
          split_ifs <;> first | omega | ring
        · split_ifs <;> first | omega | ring

/-- Inner-product matrix-entry formula for `tridiagToeplitzOp` in the standard orthonormal basis
`lp.single 2 · 1` of `ℓ²(ℕ, ℂ)`. -/
theorem inner_single_tridiagToeplitzOp_single {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (i j : ℕ) :
    ⟪lp.single 2 i (1 : ℂ), tridiagToeplitzOp hk a b c (lp.single 2 j 1)⟫_ℂ =
      tridiagCoeff hk a b c i j := by
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, tridiagToeplitzOp_single_apply]

/-- Rank-one `(0, 0)` coordinate projection on `ℓ²(ℕ, ℂ)` used to form the boundary perturbation
`T^α(f)`. -/
private def rankOneZeroCLM :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).smulRight (lp.single 2 0 (1 : ℂ))

private lemma rankOneZeroCLM_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (rankOneZeroCLM x) n = if n = 0 then x 0 else 0 := by
  change (x 0 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) n = if n = 0 then x 0 else 0
  rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

private lemma hasFiniteRange_rankOneZeroCLM :
    LinearMap.HasFiniteRange (rankOneZeroCLM : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ]
      lp (fun _ : ℕ ↦ ℂ) 2) := by
  have hle : LinearMap.range (rankOneZeroCLM : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ]
      lp (fun _ : ℕ ↦ ℂ) 2) ≤ Submodule.span ℂ {lp.single 2 0 (1 : ℂ)} := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ (x 0) (Submodule.subset_span rfl)
  have hspan : FiniteDimensional ℂ (Submodule.span ℂ ({lp.single 2 0 (1 : ℂ)} :
      Set (lp (fun _ : ℕ ↦ ℂ) 2))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have : FiniteDimensional ℂ (LinearMap.range (rankOneZeroCLM : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ]
      lp (fun _ : ℕ ↦ ℂ) 2)) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.iff_fg.mp inferInstance

/-- The boundary-perturbed tridiagonal `k`-Toeplitz operator `T^α(f)` on `ℓ²(ℕ, ℂ)`, obtained from
`tridiagToeplitzOp hk a b c` by adding `α` to the `(0, 0)` entry. -/
def perturbedTridiagToeplitzOp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (α : ℂ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  tridiagToeplitzOp hk a b c + α • rankOneZeroCLM

/-- Definitional expansion of `perturbedTridiagToeplitzOp`. -/
theorem perturbedTridiagToeplitzOp_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (α : ℂ) :
    perturbedTridiagToeplitzOp hk a b c α =
      tridiagToeplitzOp hk a b c +
        α • (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).smulRight (lp.single 2 0 (1 : ℂ)) := (rfl)

/-- Row-`0` action of `perturbedTridiagToeplitzOp`: `(T^α(f) x)_0 = (a_0 + α) x_0 + b_0 x_1`. -/
theorem perturbedTridiagToeplitzOp_apply_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (α : ℂ)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    (perturbedTridiagToeplitzOp hk a b c α x) 0 = (a ⟨0, hk⟩ + α) * x 0 + b ⟨0, hk⟩ * x 1 := by
  rw [perturbedTridiagToeplitzOp]
  change (tridiagToeplitzOp hk a b c x) 0 + α * (rankOneZeroCLM x) 0 = _
  rw [tridiagToeplitzOp_apply_zero, rankOneZeroCLM_apply]
  simp only [↓reduceIte]
  ring

/-- Row-`(m + 1)` action of `perturbedTridiagToeplitzOp` agrees with `tridiagToeplitzOp`. -/
@[simp] theorem perturbedTridiagToeplitzOp_apply_succ {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (α : ℂ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    (perturbedTridiagToeplitzOp hk a b c α x) (m + 1) =
      (tridiagToeplitzOp hk a b c x) (m + 1) := by
  rw [perturbedTridiagToeplitzOp]
  change (tridiagToeplitzOp hk a b c x) (m + 1) + α * (rankOneZeroCLM x) (m + 1) = _
  rw [rankOneZeroCLM_apply]
  simp

/-- Zero boundary perturbation recovers `tridiagToeplitzOp`. -/
@[simp] theorem perturbedTridiagToeplitzOp_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    perturbedTridiagToeplitzOp hk a b c 0 = tridiagToeplitzOp hk a b c := by
  rw [perturbedTridiagToeplitzOp]
  simp

/-- The boundary perturbation `T^α(f) - T(f)` has finite rank. -/
theorem hasFiniteRange_perturbedTridiagToeplitzOp_sub {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (α : ℂ) :
    LinearMap.HasFiniteRange
      ((perturbedTridiagToeplitzOp hk a b c α - tridiagToeplitzOp hk a b c :
        lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
        lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) := by
  have hsub : perturbedTridiagToeplitzOp hk a b c α - tridiagToeplitzOp hk a b c =
      α • rankOneZeroCLM := by
    rw [perturbedTridiagToeplitzOp, add_sub_cancel_left]
  rw [hsub]
  exact hasFiniteRange_rankOneZeroCLM.smul α

/-- The boundary perturbation `T^α(f) - T(f)` is a compact operator on `ℓ²(ℕ, ℂ)`. -/
theorem isCompactOperator_perturbedTridiagToeplitzOp_sub {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (α : ℂ) :
    IsCompactOperator (perturbedTridiagToeplitzOp hk a b c α - tridiagToeplitzOp hk a b c) :=
  LinearMap.HasFiniteRange.isCompactOperator
    (hasFiniteRange_perturbedTridiagToeplitzOp_sub hk a b c α)

/-- Boundary perturbation at `(0, 0)` preserves the Fredholm essential spectrum of
`tridiagToeplitzOp`. -/
theorem essentialSpectrum_perturbedTridiagToeplitzOp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (α : ℂ) :
    ContinuousLinearMap.essentialSpectrum ℂ (perturbedTridiagToeplitzOp hk a b c α) =
      ContinuousLinearMap.essentialSpectrum ℂ (tridiagToeplitzOp hk a b c) := by
  have hadd : perturbedTridiagToeplitzOp hk a b c α =
      tridiagToeplitzOp hk a b c +
        (perturbedTridiagToeplitzOp hk a b c α - tridiagToeplitzOp hk a b c) := by abel
  rw [hadd]
  exact ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator _
    (isCompactOperator_perturbedTridiagToeplitzOp_sub hk a b c α)

/-- The block Laurent operator `L(f)` on `Toeplitz.CircleL2VecSpace k` with symbol
`tridiagSymbolCircle hk a b c`. -/
def tridiagLaurentCircleOp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    Toeplitz.CircleL2VecSpace k →L[ℂ] Toeplitz.CircleL2VecSpace k :=
  Toeplitz.blockLaurent (tridiagSymbolCircle hk a b c)

/-- Definitional expansion of `tridiagLaurentCircleOp`. -/
theorem tridiagLaurentCircleOp_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    tridiagLaurentCircleOp hk a b c = Toeplitz.blockLaurent (tridiagSymbolCircle hk a b c) := (rfl)

/-- The bilateral tridiagonal `k`-Laurent operator `L(f)` on `ℓ²(ℤ, ℂ)`, obtained by conjugating
`tridiagLaurentCircleOp hk a b c` with `Toeplitz.circleL2VecEquivLp hk`. -/
def tridiagLaurentOp {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (Toeplitz.circleL2VecEquivLp hk : Toeplitz.CircleL2VecSpace k →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) ∘L
    tridiagLaurentCircleOp hk a b c ∘L
    ((Toeplitz.circleL2VecEquivLp hk).symm :
      lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] Toeplitz.CircleL2VecSpace k)

/-- Definitional expansion of `tridiagLaurentOp`. -/
theorem tridiagLaurentOp_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    tridiagLaurentOp hk a b c =
      (Toeplitz.circleL2VecEquivLp hk : Toeplitz.CircleL2VecSpace k →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) ∘L
        tridiagLaurentCircleOp hk a b c ∘L
        ((Toeplitz.circleL2VecEquivLp hk).symm :
          lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] Toeplitz.CircleL2VecSpace k) := (rfl)

private lemma intMod_toNat_lt {k : ℕ} (hk : 0 < k) (n : ℤ) : (n.emod (k : ℤ)).toNat < k := by
  have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  have h0 : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n hkZ.ne'
  have hlt : n % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos n hkZ
  change (n % (k : ℤ)).toNat < k
  omega

/-- The canonical `Fin k` remainder `(n mod k)` of an integer `n : ℤ` modulo `k > 0`. -/
def intModFin {k : ℕ} (hk : 0 < k) (n : ℤ) : Fin k :=
  ⟨(n.emod (k : ℤ)).toNat, intMod_toNat_lt hk n⟩

/-- Definitional expansion of `intModFin`. -/
theorem intModFin_def {k : ℕ} (hk : 0 < k) (n : ℤ) :
    intModFin hk n =
      ⟨(n.emod (k : ℤ)).toNat,
        (Int.toNat_lt (Int.emod_nonneg n (Nat.cast_pos.mpr hk).ne')).mpr
          (Int.emod_lt_of_pos n (Nat.cast_pos.mpr hk))⟩ :=
  Fin.ext rfl

@[simp] theorem val_intModFin {k : ℕ} (hk : 0 < k) (n : ℤ) :
    (intModFin hk n).1 = (n.emod (k : ℤ)).toNat := (rfl)

@[simp] theorem intModFin_natCast {k : ℕ} (hk : 0 < k) (n : ℕ) :
    intModFin hk (n : ℤ) = ⟨n % k, Nat.mod_lt n hk⟩ := by
  apply Fin.ext
  change ((n : ℤ) % (k : ℤ)).toNat = n % k
  rw [← Int.natCast_emod, Int.toNat_natCast]

/-- Coordinate recurrence of the bilateral tridiagonal `k`-Laurent operator `L(f)` on `ℓ²(ℤ, ℂ)`:
`(L(f) x)_n = c_{(n - 1) mod k} x_{n - 1} + a_{n mod k} x_n + b_{n mod k} x_{n + 1}`. -/
theorem tridiagLaurentOp_apply {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    (tridiagLaurentOp hk a b c x) n =
      c (intModFin hk (n - 1)) * x (n - 1) +
        a (intModFin hk n) * x n +
        b (intModFin hk n) * x (n + 1) := by
  let g : Toeplitz.CircleL2VecSpace k := (Toeplitz.circleL2VecEquivLp hk).symm x
  let r : Fin k := intModFin hk n
  let q : ℤ := n.ediv (k : ℤ)
  have hkZ : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
  have hmod0 : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n hkZ.ne'
  have hr_cast : (r.1 : ℤ) = n % (k : ℤ) := Int.toNat_of_nonneg hmod0
  have hdivmod : q * (k : ℤ) + (r.1 : ℤ) = n := by
    rw [hr_cast]
    exact Int.ediv_mul_add_emod n (k : ℤ)
  have hact : (tridiagLaurentOp hk a b c x) n =
      (fourierBasis (T := 1)).repr
        (Toeplitz.blockLaurent (tridiagSymbolCircle hk a b c) g r) q := by
    rw [tridiagLaurentOp_def, tridiagLaurentCircleOp_def]
    exact Toeplitz.circleL2VecEquivLp_apply hk
      (Toeplitz.blockLaurent (tridiagSymbolCircle hk a b c) g) n
  rw [hact, Toeplitz.blockLaurent_apply, map_sum, lp.coeFn_sum, Finset.sum_apply]
  have hentry : ∀ j : Fin k,
      (fourierBasis (T := 1)).repr
        (Toeplitz.continuousMatrixToLinf (tridiagSymbolCircle hk a b c) r j • g j) q =
      blockAMinus1 hk b r j * x ((q + 1) * (k : ℤ) + (j.1 : ℤ)) +
        blockA0 a b c r j * x (q * (k : ℤ) + (j.1 : ℤ)) +
        blockAPlus1 hk c r j * x ((q - 1) * (k : ℤ) + (j.1 : ℤ)) := by
    intro j
    rw [fourierBasis_repr_mul_entry]
    dsimp only [g]
    rw [Toeplitz.circleL2VecEquivLp_symm_apply, Toeplitz.circleL2VecEquivLp_symm_apply,
      Toeplitz.circleL2VecEquivLp_symm_apply]
  simp_rw [hentry, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin k, blockAMinus1 hk b r j * x ((q + 1) * (k : ℤ) + (j.1 : ℤ))) =
      if r.1 = k - 1 then
        b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x ((q + 1) * (k : ℤ))
      else 0 := by
    simpa [add_zero] using sum_blockAMinus1_mul hk b r (fun j ↦ x ((q + 1) * (k : ℤ) + (j.1 : ℤ)))
  have hsub_lt : r.1 - 1 < k := lt_of_le_of_lt (Nat.sub_le _ _) r.2
  have h2 : (∑ j : Fin k, blockA0 a b c r j * x (q * (k : ℤ) + (j.1 : ℤ))) =
      (if 0 < r.1 then c ⟨r.1 - 1, hsub_lt⟩ * x (q * (k : ℤ) + ((r.1 - 1 : ℕ) : ℤ)) else 0) +
        a r * x (q * (k : ℤ) + (r.1 : ℤ)) +
        (if r.1 + 1 < k then
          b r * x (q * (k : ℤ) + ((r.1 + 1 : ℕ) : ℤ))
        else 0) :=
    sum_blockA0_mul a b c r (fun m ↦ x (q * (k : ℤ) + (m : ℤ)))
  have h3 : (∑ j : Fin k, blockAPlus1 hk c r j * x ((q - 1) * (k : ℤ) + (j.1 : ℤ))) =
      if r.1 = 0 then
        c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x ((q - 1) * (k : ℤ) + ((k - 1 : ℕ) : ℤ))
      else 0 := by
    simpa using sum_blockAPlus1_mul hk c r (fun j ↦ x ((q - 1) * (k : ℤ) + (j.1 : ℤ)))
  rw [h1, h2, h3, hdivmod]
  have hb_term :
      (if r.1 = k - 1 then
          b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x ((q + 1) * (k : ℤ))
        else 0) +
        (if r.1 + 1 < k then
          b r * x (q * (k : ℤ) + ((r.1 + 1 : ℕ) : ℤ))
        else 0) =
      b r * x (n + 1) := by
    split_ifs with hlast hlt
    · exfalso; omega
    · have hidx : (q + 1) * (k : ℤ) = n + 1 := by
        have hrk : (r.1 : ℤ) + 1 = (k : ℤ) := by omega
        linarith
      have hfin : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) = r := Fin.ext hlast.symm
      rw [add_zero, hidx, hfin]
    · have hidx : q * (k : ℤ) + ((r.1 + 1 : ℕ) : ℤ) = n + 1 := by push_cast; linarith
      rw [zero_add, hidx]
    · exfalso; omega
  have hc_term :
      (if 0 < r.1 then
          c ⟨r.1 - 1, hsub_lt⟩ * x (q * (k : ℤ) + ((r.1 - 1 : ℕ) : ℤ))
        else 0) +
        (if r.1 = 0 then
          c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x ((q - 1) * (k : ℤ) + ((k - 1 : ℕ) : ℤ))
        else 0) =
      c (intModFin hk (n - 1)) * x (n - 1) := by
    by_cases hr0 : r.1 = 0
    · have hidx : (q - 1) * (k : ℤ) + ((k - 1 : ℕ) : ℤ) = n - 1 := by
        have hkm : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have hr0Z : (r.1 : ℤ) = 0 := by omega
        linarith
      have hmodprev : ((n - 1).emod (k : ℤ)).toNat = k - 1 := by
        change ((n - 1) % (k : ℤ)).toNat = k - 1
        rw [← hidx, Int.add_comm, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (Nat.sub_lt hk Nat.one_pos)),
          Int.toNat_natCast]
      have hfin : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) = intModFin hk (n - 1) :=
        Fin.ext hmodprev.symm
      have hs1 : (if 0 < r.1 then
          c ⟨r.1 - 1, hsub_lt⟩ * x (q * (k : ℤ) + ((r.1 - 1 : ℕ) : ℤ))
        else 0) = 0 := by simp [hr0]
      have hs2 : (if r.1 = 0 then
          c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x ((q - 1) * (k : ℤ) + ((k - 1 : ℕ) : ℤ))
        else 0) = c (intModFin hk (n - 1)) * x (n - 1) := by
        simp only [hr0, ↓reduceIte, hidx, hfin]
      rw [hs1, hs2, zero_add]
    · have hpos : 0 < r.1 := Nat.pos_of_ne_zero hr0
      have hidx : q * (k : ℤ) + ((r.1 - 1 : ℕ) : ℤ) = n - 1 := by
        have hrm : ((r.1 - 1 : ℕ) : ℤ) = (r.1 : ℤ) - 1 := by omega
        linarith
      have hmodprev : ((n - 1).emod (k : ℤ)).toNat = r.1 - 1 := by
        change ((n - 1) % (k : ℤ)).toNat = r.1 - 1
        rw [← hidx, Int.add_comm, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hsub_lt),
          Int.toNat_natCast]
      have hfin : (⟨r.1 - 1, hsub_lt⟩ : Fin k) = intModFin hk (n - 1) := Fin.ext hmodprev.symm
      have hs1 : (if 0 < r.1 then
          c ⟨r.1 - 1, hsub_lt⟩ * x (q * (k : ℤ) + ((r.1 - 1 : ℕ) : ℤ))
        else 0) = c (intModFin hk (n - 1)) * x (n - 1) := by
        simp only [hpos, ↓reduceIte, hidx, hfin]
      have hs2 : (if r.1 = 0 then
          c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * x ((q - 1) * (k : ℤ) + ((k - 1 : ℕ) : ℤ))
        else 0) = 0 := by simp [hr0]
      rw [hs1, hs2, add_zero]
  linear_combination hb_term + hc_term

/-! ### 4. Finite Tridiagonal $k$-Toeplitz Matrices $\mathbf{A}_N$ and Perturbed Matrices -/

/-- The `N × N` finite truncated tridiagonal `k`-Toeplitz matrix `A_N`. -/
def tridiagToeplitzMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ tridiagCoeff hk a b c i.1 j.1

/-- Definitional expansion of `tridiagToeplitzMatrix`. -/
theorem tridiagToeplitzMatrix_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (N : ℕ) :
    tridiagToeplitzMatrix hk a b c N = Matrix.of fun i j ↦ tridiagCoeff hk a b c i.1 j.1 := (rfl)

@[simp] theorem tridiagToeplitzMatrix_apply {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (N : ℕ)
    (i j : Fin N) :
    tridiagToeplitzMatrix hk a b c N i j = tridiagCoeff hk a b c i.1 j.1 := (rfl)

/-- The `N × N` corner-perturbed tridiagonal `k`-Toeplitz matrix `A_N^{(α, β)}`, obtained by
adding `α` at `(0, 0)` and `β` at `(N - 1, N - 1)` (both additively on the diagonal; for `N = 1`
this adds `α + β` at `(0, 0)`, and for `N ≥ 2` it perturbs the two distinct diagonal corners). -/
def perturbedTridiagMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (α β : ℂ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    tridiagCoeff hk a b c i.1 j.1 +
      (if i.1 = 0 ∧ j.1 = 0 then α else 0) +
      (if i.1 = N - 1 ∧ j.1 = N - 1 then β else 0)

/-- Definitional expansion of `perturbedTridiagMatrix`. -/
theorem perturbedTridiagMatrix_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (α β : ℂ) (N : ℕ) :
    perturbedTridiagMatrix hk a b c α β N =
      Matrix.of fun i j ↦
        tridiagCoeff hk a b c i.1 j.1 +
          (if i.1 = 0 ∧ j.1 = 0 then α else 0) +
          (if i.1 = N - 1 ∧ j.1 = N - 1 then β else 0) := (rfl)

@[simp] theorem perturbedTridiagMatrix_apply {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (α β : ℂ) (N : ℕ) (i j : Fin N) :
    perturbedTridiagMatrix hk a b c α β N i j =
      tridiagCoeff hk a b c i.1 j.1 +
        (if i.1 = 0 ∧ j.1 = 0 then α else 0) +
        (if i.1 = N - 1 ∧ j.1 = N - 1 then β else 0) := (rfl)

@[simp] theorem perturbedTridiagMatrix_zero_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (N : ℕ) :
    perturbedTridiagMatrix hk a b c 0 0 N = tridiagToeplitzMatrix hk a b c N := by
  ext i j
  simp

/-! ### 5. Spectral Sets, Winding Regions, and Closed $\varepsilon$-Pseudospectrum -/

/-- The determinant-zero spectral set
`σ_det(f) = {μ ∈ ℂ | ∃ t ∈ UnitAddCircle, det(f(e^{2π i t}) - μ I_k) = 0}`. -/
def sigmaDet {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) : Set ℂ :=
  Toeplitz.detRange (tridiagSymbolCircle hk a b c)

/-- Definitional expansion of `sigmaDet`. -/
theorem sigmaDet_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    sigmaDet hk a b c = Toeplitz.detRange (tridiagSymbolCircle hk a b c) := (rfl)

@[simp, grind =] theorem mem_sigmaDet_iff {k : ℕ} {hk : 0 < k} {a b c : Fin k → ℂ} {μ : ℂ} :
    μ ∈ sigmaDet hk a b c ↔
      ∃ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det = 0 := by
  rw [sigmaDet_def, Toeplitz.mem_detRange_iff]

private lemma fourier_one_surj_sphere (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ t : UnitAddCircle, fourier (T := 1) 1 t = z := by
  let x : ℝ := Complex.arg z / (2 * Real.pi)
  refine ⟨(x : UnitAddCircle), ?_⟩
  rw [fourier_coe_apply]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ) =
        (Complex.arg z : ℂ) * Complex.I := by
    simp only [x, Int.cast_one, mul_one, Complex.ofReal_one, div_one, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hpi]
  rw [harg]
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at hpolar

private lemma norm_fourier_one (t : UnitAddCircle) : ‖fourier (T := 1) 1 t‖ = 1 := by
  have h := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
  have ht : t ∈ (fun x : ℝ ↦ (x : UnitAddCircle)) '' Set.Ico 0 (0 + 1) := by
    rw [h]; exact Set.mem_univ t
  obtain ⟨x, -, rfl⟩ := ht
  rw [fourier_coe_apply]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Unit-circle characterization of `sigmaDet`:
`μ ∈ sigmaDet hk a b c ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ (tridiagSymbol hk a b c z - μ • 1).det = 0`. -/
theorem mem_sigmaDet_iff_exists_norm_one {k : ℕ} {hk : 0 < k} {a b c : Fin k → ℂ} {μ : ℂ} :
    μ ∈ sigmaDet hk a b c ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ (tridiagSymbol hk a b c z - μ • 1).det = 0 := by
  rw [mem_sigmaDet_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨fourier (T := 1) 1 t, norm_fourier_one t, ht⟩
  · rintro ⟨z, hz, hdet⟩
    obtain ⟨t, rfl⟩ := fourier_one_surj_sphere z hz
    exact ⟨t, hdet⟩

/-- The nonzero-winding spectral region
`σ_wind(f) = {μ ∈ ℂ \ σ_det(f) | wind(det(f(·) - μ I_k), 0) ≠ 0}`. -/
def sigmaWind {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) : Set ℂ :=
  {μ : ℂ |
    ∃ h : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0,
      Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
          ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩ h ≠ 0}

/-- Definitional expansion of `sigmaWind`. -/
theorem sigmaWind_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) :
    sigmaWind hk a b c =
      {μ : ℂ |
        ∃ h : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0,
          Toeplitz.unitCircleWinding
            ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
              ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩ h ≠
            0} := (rfl)

@[simp, grind =] theorem mem_sigmaWind_iff {k : ℕ} {hk : 0 < k} {a b c : Fin k → ℂ} {μ : ℂ} :
    μ ∈ sigmaWind hk a b c ↔
      ∃ h : ∀ t : UnitAddCircle, (tridiagSymbolCircle hk a b c t - μ • 1).det ≠ 0,
        Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolCircle hk a b c t - μ • 1).det,
            ((tridiagSymbolCircle hk a b c).continuous.sub continuous_const).matrix_det⟩ h ≠
          0 := Iff.rfl

/-- Every point of `sigmaWind hk a b c` lies outside `sigmaDet hk a b c`. -/
theorem notMem_sigmaDet_of_mem_sigmaWind {k : ℕ} {hk : 0 < k} {a b c : Fin k → ℂ} {μ : ℂ}
    (hμ : μ ∈ sigmaWind hk a b c) : μ ∉ sigmaDet hk a b c := by
  obtain ⟨h, -⟩ := hμ
  rw [mem_sigmaDet_iff]
  push Not
  exact h

/-- The positive-winding pseudospectral region `Ω_r` on the scaled circle `|z| = r`. -/
def omegaLower {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (r : ℝ) : Set ℂ :=
  {μ : ℂ |
    ∃ h : ∀ t : UnitAddCircle, (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det ≠ 0,
      0 < Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det,
          ((tridiagSymbolScaledCircle hk a b c r).continuous.sub continuous_const).matrix_det⟩ h}

/-- Definitional expansion of `omegaLower`. -/
theorem omegaLower_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (r : ℝ) :
    omegaLower hk a b c r =
      {μ : ℂ |
        ∃ h : ∀ t : UnitAddCircle, (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det ≠ 0,
          0 < Toeplitz.unitCircleWinding
            ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det,
              ((tridiagSymbolScaledCircle hk a b c r).continuous.sub
                continuous_const).matrix_det⟩ h} := (rfl)

@[simp, grind =] theorem mem_omegaLower_iff {k : ℕ} {hk : 0 < k} {a b c : Fin k → ℂ} {r : ℝ}
    {μ : ℂ} :
    μ ∈ omegaLower hk a b c r ↔
      ∃ h : ∀ t : UnitAddCircle, (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det ≠ 0,
        0 < Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c r t - μ • 1).det,
            ((tridiagSymbolScaledCircle hk a b c r).continuous.sub
              continuous_const).matrix_det⟩ h := Iff.rfl

/-- The negative-winding pseudospectral region `Ω^R` on the scaled circle `|z| = R`. -/
def omegaUpper {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (R : ℝ) : Set ℂ :=
  {μ : ℂ |
    ∃ h : ∀ t : UnitAddCircle, (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det ≠ 0,
      Toeplitz.unitCircleWinding
        ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det,
          ((tridiagSymbolScaledCircle hk a b c R).continuous.sub continuous_const).matrix_det⟩ h <
        0}

/-- Definitional expansion of `omegaUpper`. -/
theorem omegaUpper_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (R : ℝ) :
    omegaUpper hk a b c R =
      {μ : ℂ |
        ∃ h : ∀ t : UnitAddCircle, (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det ≠ 0,
          Toeplitz.unitCircleWinding
            ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det,
              ((tridiagSymbolScaledCircle hk a b c R).continuous.sub
                continuous_const).matrix_det⟩ h < 0} := (rfl)

@[simp, grind =] theorem mem_omegaUpper_iff {k : ℕ} {hk : 0 < k} {a b c : Fin k → ℂ} {R : ℝ}
    {μ : ℂ} :
    μ ∈ omegaUpper hk a b c R ↔
      ∃ h : ∀ t : UnitAddCircle, (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det ≠ 0,
        Toeplitz.unitCircleWinding
          ⟨fun t ↦ (tridiagSymbolScaledCircle hk a b c R t - μ • 1).det,
            ((tridiagSymbolScaledCircle hk a b c R).continuous.sub
              continuous_const).matrix_det⟩ h < 0 := Iff.rfl

/-- The closed `ε`-pseudospectrum of a complex square matrix `A : Matrix ι ι ℂ` with respect to
the Euclidean `ℓ²` operator norm, returning `∅` for `ε ≤ 0`. -/
def closedPseudospectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | 0 < ε ∧ (z ∈ spectrum ℂ A ∨ ε⁻¹ ≤ ‖(z • 1 - A)⁻¹‖)}

/-- Definitional expansion of `closedPseudospectrum`. -/
theorem closedPseudospectrum_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) :
    closedPseudospectrum A ε =
      {z : ℂ | 0 < ε ∧ (z ∈ spectrum ℂ A ∨ ε⁻¹ ≤ ‖(z • 1 - A)⁻¹‖)} := (rfl)

@[simp, grind =] theorem mem_closedPseudospectrum_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ closedPseudospectrum A ε ↔
      0 < ε ∧ (z ∈ spectrum ℂ A ∨ ε⁻¹ ≤ ‖(z • 1 - A)⁻¹‖) := Iff.rfl

/-- The open `ε`-pseudospectrum `Matrix.pseudospectrum` is contained in `closedPseudospectrum`. -/
theorem pseudospectrum_subset_closedPseudospectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) :
    A.pseudospectrum ε ⊆ closedPseudospectrum A ε := by
  intro z hz
  rw [Matrix.mem_pseudospectrum_iff] at hz
  exact ⟨hz.1, hz.2.imp_right le_of_lt⟩

/-- Every point of `spectrum ℂ A` belongs to `closedPseudospectrum A ε` for `0 < ε`. -/
theorem spectrum_subset_closedPseudospectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {ε : ℝ} (hε : 0 < ε) :
    spectrum ℂ A ⊆ closedPseudospectrum A ε :=
  fun _ hz ↦ ⟨hε, Or.inl hz⟩

/-- Monotonicity of `closedPseudospectrum` in `ε`. -/
theorem closedPseudospectrum_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    closedPseudospectrum A ε₁ ⊆ closedPseudospectrum A ε₂ := by
  intro z ⟨h1, hz⟩
  exact ⟨h1.trans_le hε, hz.imp_right fun hle ↦ (inv_anti₀ h1 hε).trans hle⟩

/-- Any unit vector `x : EuclideanSpace ℂ ι` with `‖(z • 1 - A).toEuclideanLin x‖ ≤ ε` witnesses
`z ∈ closedPseudospectrum A ε` (for `0 < ε`). -/
theorem mem_closedPseudospectrum_of_norm_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ} (hε : 0 < ε) {x : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) (hle : ‖(z • 1 - A).toEuclideanLin x‖ ≤ ε) :
    z ∈ closedPseudospectrum A ε := by
  refine ⟨hε, ?_⟩
  by_cases hz : z ∈ spectrum ℂ A
  · exact Or.inl hz
  · right
    let R : Matrix ι ι ℂ := (z • (1 : Matrix ι ι ℂ) - A)⁻¹
    let y : EuclideanSpace ℂ ι := (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x
    have hmul : R * (z • 1 - A) = 1 := by
      refine Matrix.nonsing_inv_mul _ ?_
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] using
        hz
    have hx_eq : x = Matrix.toEuclideanCLM (𝕜 := ℂ) R y := by
      change x = R.toEuclideanLin ((z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x)
      have hmul_lin : (R * (z • 1 - A)).toEuclideanLin x =
          R.toEuclideanLin ((z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      have hone_lin : (1 : Matrix ι ι ℂ).toEuclideanLin x = x := by
        simp [Matrix.toEuclideanLin]
      rw [← hmul_lin, hmul, hone_lin]
    have hnorm_le : 1 ≤ ‖R‖ * ‖y‖ := by
      calc 1 = ‖x‖ := hx.symm
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R y‖ := congrArg Norm.norm hx_eq
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) R‖ * ‖y‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℂ) R).le_opNorm y
        _ = ‖R‖ * ‖y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
    have hmul_le : 1 ≤ ‖R‖ * ε :=
      hnorm_le.trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
    exact (inv_le_iff_one_le_mul₀ hε).mpr (mul_comm ε ‖R‖ ▸ hmul_le)

end Papers.arxiv_2401_12626
end
