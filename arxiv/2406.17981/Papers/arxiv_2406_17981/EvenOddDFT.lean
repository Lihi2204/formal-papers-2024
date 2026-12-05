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

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Even-Odd Fourier Splitting, Branch Merging, and Reflection Symmetry

1D phase-shift operators `P` and `Pᴴ`, even-odd discrete Fourier transform splitting of a
zero-padded vector `ṽ = [v, 0]`, inverse DFT branch merging (`mrgBrn`), and Fourier reflection
symmetries for palindromic and anti-palindromic vectors.

## Main declarations

- `Papers.arxiv_2406_17981.phaseShiftDiag` and `invPhaseShiftDiag`: diagonal phase shift
  `P = diag(exp(-i * π * k / n))` and its conjugate inverse `Pᴴ = diag(exp(i * π * k / n))`.
- `Papers.arxiv_2406_17981.zeroPad1D`, `evenIdx`, `oddIdx`, `interleave1D`, `projFirstHalf`:
  1D zero-padding, even/odd frequency indexing, interleaving, and upper-half projection.
- `Papers.arxiv_2406_17981.scaledDFT` and `scaledIDFT`: `1 / n`-normalized forward DFT and
  unnormalized inverse DFT, bridged to unitary `Matrix.dftMatrix` and `Matrix.posDFTMatrix`.
- `Papers.arxiv_2406_17981.scaledDFT_zeroPad1D_even`, `scaledDFT_zeroPad1D_odd`,
  `dftMatrix_zeroPad1D_even`, and `dftMatrix_zeroPad1D_odd`: even-odd DFT splitting identities.
- `Papers.arxiv_2406_17981.mergeBranch1D`, `projFirstHalf_scaledIDFT_interleave`, and
  `projFirstHalf_posDFTMatrix_interleave`: inverse DFT branch merging identities.
- `Papers.arxiv_2406_17981.scaledDFT_palindromic_reflection` and
  `scaledDFT_antiPalindromic_reflection`: reflection symmetry and skew-symmetry of DFT
  coefficients.

## Source correspondence

- `toeMul.tex` (`arXiv:2406.17981v1`, Section II.A,
  lines 147–207; Section II.B, line 259; Section II.C, lines 434–463):
  - Phase shift `P` (lines 168, 176): `phaseShiftDiag`, `invPhaseShiftDiag`.
  - Even-odd splitting (lines 169–196): `scaledDFT_zeroPad1D_even`,
    `scaledDFT_zeroPad1D_odd`, `scaledDFT_zeroPad1D_pair_sum`, `dftMatrix_zeroPad1D_even`,
    `dftMatrix_zeroPad1D_odd`.
  - Branch merging (lines 201–206, 259): `mergeBranch1D`, `projFirstHalf_scaledIDFT_interleave`,
    `projFirstHalf_scaledIDFT_interleave_half`, `projFirstHalf_posDFTMatrix_interleave`.
  - Symmetry & skew-symmetry (lines 434–463): `scaledDFT_palindromic_reflection`,
    `scaledDFT_antiPalindromic_reflection`.
-/

public section

open scoped BigOperators Matrix
open Complex

namespace Papers.arxiv_2406_17981

/-! ### 1. Diagonal phase shift operators `P` and `Pᴴ` -/

/-- `k`-th diagonal entry `exp(-i * π * k / n)` of the phase-shift operator `P`. -/
noncomputable def phaseShiftEntry (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (n : ℂ))

theorem phaseShiftEntry_def (n : ℕ) (k : Fin n) :
    phaseShiftEntry n k = Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (n : ℂ)) := by
  unfold phaseShiftEntry; rfl

/-- `k`-th diagonal entry `exp(i * π * k / n)` of the conjugate phase-shift operator `Pᴴ`. -/
noncomputable def invPhaseShiftEntry (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (k : ℂ) / (n : ℂ))

theorem invPhaseShiftEntry_def (n : ℕ) (k : Fin n) :
    invPhaseShiftEntry n k = Complex.exp (Complex.I * Real.pi * (k : ℂ) / (n : ℂ)) := by
  unfold invPhaseShiftEntry; rfl

@[simp]
theorem phaseShiftEntry_mul_inv (n : ℕ) (k : Fin n) :
    phaseShiftEntry n k * invPhaseShiftEntry n k = 1 := by
  rw [phaseShiftEntry_def, invPhaseShiftEntry_def, ← Complex.exp_add]
  have h : -Complex.I * Real.pi * (k : ℂ) / (n : ℂ) +
      Complex.I * Real.pi * (k : ℂ) / (n : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]

@[simp]
theorem invPhaseShiftEntry_mul (n : ℕ) (k : Fin n) :
    invPhaseShiftEntry n k * phaseShiftEntry n k = 1 := by
  rw [mul_comm, phaseShiftEntry_mul_inv]

theorem star_phaseShiftEntry (n : ℕ) (k : Fin n) :
    star (phaseShiftEntry n k) = invPhaseShiftEntry n k := by
  rw [phaseShiftEntry_def, invPhaseShiftEntry_def]
  change (starRingEnd ℂ) (Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (n : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
  ring

/-- Diagonal phase-shift matrix `P = diag(exp(-i * π * k / n))` of order `n`. -/
noncomputable def phaseShiftDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (phaseShiftEntry n)

theorem phaseShiftDiag_def (n : ℕ) :
    phaseShiftDiag n = Matrix.diagonal (phaseShiftEntry n) := by
  unfold phaseShiftDiag; rfl

/-- Conjugate inverse diagonal phase-shift matrix `Pᴴ = diag(exp(i * π * k / n))` of order `n`. -/
noncomputable def invPhaseShiftDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (invPhaseShiftEntry n)

theorem invPhaseShiftDiag_def (n : ℕ) :
    invPhaseShiftDiag n = Matrix.diagonal (invPhaseShiftEntry n) := by
  unfold invPhaseShiftDiag; rfl

@[simp]
theorem phaseShiftDiag_mulVec_apply (n : ℕ) (v : Fin n → ℂ) (k : Fin n) :
    (phaseShiftDiag n *ᵥ v) k = phaseShiftEntry n k * v k := by
  simp [phaseShiftDiag_def, Matrix.mulVec_diagonal]

@[simp]
theorem invPhaseShiftDiag_mulVec_apply (n : ℕ) (v : Fin n → ℂ) (k : Fin n) :
    (invPhaseShiftDiag n *ᵥ v) k = invPhaseShiftEntry n k * v k := by
  simp [invPhaseShiftDiag_def, Matrix.mulVec_diagonal]

@[simp]
theorem phaseShiftDiag_mul_inv (n : ℕ) :
    phaseShiftDiag n * invPhaseShiftDiag n = 1 := by
  ext i j
  rw [phaseShiftDiag_def, invPhaseShiftDiag_def, Matrix.diagonal_mul_diagonal]
  simp [Matrix.one_apply]

@[simp]
theorem inv_mul_phaseShiftDiag (n : ℕ) :
    invPhaseShiftDiag n * phaseShiftDiag n = 1 := by
  ext i j
  rw [phaseShiftDiag_def, invPhaseShiftDiag_def, Matrix.diagonal_mul_diagonal]
  simp [Matrix.one_apply]

theorem conjTranspose_phaseShiftDiag (n : ℕ) :
    (phaseShiftDiag n)ᴴ = invPhaseShiftDiag n := by
  ext i j
  simp only [phaseShiftDiag_def, invPhaseShiftDiag_def, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply]
  split_ifs with h1 h2 h2
  · subst h1
    exact star_phaseShiftEntry n j
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-! ### 2. 1D zero-padding, even/odd frequency indices, and interleaving -/

/-- 1D zero-padded vector `ṽ = [v, 0]` of length `2 * n`. -/
def zeroPad1D {n : ℕ} {R : Type*} [Zero R] (v : Fin n → R) : Fin (2 * n) → R :=
  fun (k : Fin (2 * n)) ↦ if hk : (k : ℕ) < n then v ⟨k, hk⟩ else 0

theorem zeroPad1D_def {n : ℕ} {R : Type*} [Zero R] (v : Fin n → R) :
    zeroPad1D v = fun (k : Fin (2 * n)) ↦ if hk : (k : ℕ) < n then v ⟨k, hk⟩ else 0 := by
  unfold zeroPad1D; rfl

@[simp]
theorem zeroPad1D_castLE {n : ℕ} {R : Type*} [Zero R] (v : Fin n → R) (k : Fin n) :
    zeroPad1D v (Fin.castLE (by omega) k) = v k := by
  rw [zeroPad1D_def]
  simp [Fin.val_castLE, k.isLt]

theorem zeroPad1D_of_ge {n : ℕ} {R : Type*} [Zero R] (v : Fin n → R)
    {k : Fin (2 * n)} (hk : n ≤ (k : ℕ)) :
    zeroPad1D v k = 0 := by
  rw [zeroPad1D_def]
  simp [not_lt.mpr hk]

/-- Even index `2 * l` in `Fin (2 * n)`. -/
def evenIdx {n : ℕ} (l : Fin n) : Fin (2 * n) :=
  ⟨2 * l.1, by omega⟩

@[simp]
theorem evenIdx_val {n : ℕ} (l : Fin n) : (evenIdx l : ℕ) = 2 * l.1 := by
  unfold evenIdx; rfl

/-- Odd index `2 * l + 1` in `Fin (2 * n)`. -/
def oddIdx {n : ℕ} (l : Fin n) : Fin (2 * n) :=
  ⟨2 * l.1 + 1, by omega⟩

@[simp]
theorem oddIdx_val {n : ℕ} (l : Fin n) : (oddIdx l : ℕ) = 2 * l.1 + 1 := by
  unfold oddIdx; rfl

/-- Interleave even-indexed entries `uEven` and odd-indexed entries `uOdd` into length `2 * n`. -/
def interleave1D {n : ℕ} {α : Type*} (uEven uOdd : Fin n → α) : Fin (2 * n) → α :=
  fun m ↦ if Even (m : ℕ) then uEven ⟨m.1 / 2, by omega⟩ else uOdd ⟨m.1 / 2, by omega⟩

@[simp]
theorem interleave1D_evenIdx {n : ℕ} {α : Type*} (uEven uOdd : Fin n → α) (l : Fin n) :
    interleave1D uEven uOdd (evenIdx l) = uEven l := by
  simp [interleave1D, evenIdx]

@[simp]
theorem interleave1D_oddIdx {n : ℕ} {α : Type*} (uEven uOdd : Fin n → α) (l : Fin n) :
    interleave1D uEven uOdd (oddIdx l) = uOdd l := by
  have hodd : ¬ Even (2 * l.1 + 1) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨l.1, rfl⟩
  have hdiv : (2 * l.1 + 1) / 2 = l.1 := by omega
  simp [interleave1D, oddIdx, hodd, hdiv]

/-- Project a length-`2 * n` vector onto its first `n` entries. -/
def projFirstHalf {n : ℕ} {α : Type*} (w : Fin (2 * n) → α) : Fin n → α :=
  fun k ↦ w (Fin.castLE (by omega) k)

@[simp]
theorem projFirstHalf_apply {n : ℕ} {α : Type*} (w : Fin (2 * n) → α) (k : Fin n) :
    projFirstHalf w k = w (Fin.castLE (by omega) k) := by
  unfold projFirstHalf; rfl

/-! ### 3. `1 / n`-normalized DFT, unitary DFT, and even-odd splitting -/

/-- `1 / n`-normalized 1D DFT `(𝓕_n v)_l = (1 / n) ∑_k v_k exp(-2πi l k / n)`. -/
noncomputable def scaledDFT (n : ℕ) (v : Fin n → ℂ) (l : Fin n) : ℂ :=
  ((n : ℂ)⁻¹) *
    ∑ k : Fin n, v k * Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (n : ℂ))

theorem scaledDFT_def (n : ℕ) (v : Fin n → ℂ) (l : Fin n) :
    scaledDFT n v l =
      ((n : ℂ)⁻¹) *
        ∑ k : Fin n,
          v k * Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (n : ℂ)) := by
  unfold scaledDFT; rfl

/-- Unnormalized 1D inverse DFT `(𝓕_n⁻¹ w)_k = ∑_l w_l exp(2πi l k / n)`. -/
noncomputable def scaledIDFT (n : ℕ) (w : Fin n → ℂ) (k : Fin n) : ℂ :=
  ∑ l : Fin n, w l * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (n : ℂ))

theorem scaledIDFT_def (n : ℕ) (w : Fin n → ℂ) (k : Fin n) :
    scaledIDFT n w k =
      ∑ l : Fin n,
        w l * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (n : ℂ)) := by
  unfold scaledIDFT; rfl

theorem scaledDFT_eq_dftMatrix_mulVec (n : ℕ) (v : Fin n → ℂ) (l : Fin n) :
    scaledDFT n v l = ((Real.sqrt n : ℂ)⁻¹) * (Matrix.dftMatrix n *ᵥ v) l := by
  rw [scaledDFT_def, Matrix.mulVec, dotProduct]
  have hsqrt : ((Real.sqrt n : ℂ)⁻¹) * ((Real.sqrt n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  simp only [Matrix.dftMatrix_apply]
  rw [← hsqrt, mul_assoc]
  refine congrArg ((Real.sqrt n : ℂ)⁻¹ * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem scaledIDFT_eq_posDFTMatrix_mulVec (n : ℕ) (w : Fin n → ℂ) (k : Fin n) :
    scaledIDFT n w k = (Real.sqrt n : ℂ) * (Matrix.posDFTMatrix n *ᵥ w) k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact k.elim0
  · rw [scaledIDFT_def, Matrix.mulVec, dotProduct]
    have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))
    simp only [Matrix.posDFTMatrix_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hinv : (Real.sqrt n : ℂ) * ((Real.sqrt n : ℂ)⁻¹) = 1 :=
      mul_inv_cancel₀ hsqrt_ne
    calc
      w l * Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (n : ℂ))
          = ((Real.sqrt n : ℂ) * (Real.sqrt n : ℂ)⁻¹) *
              (w l * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (n : ℂ))) := by
            rw [hinv, one_mul]
            congr 2; ring
      _ = (Real.sqrt n : ℂ) *
            ((Real.sqrt n : ℂ)⁻¹ *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (l : ℂ) / (n : ℂ)) * w l) := by
          ring

/-- Left-invertibility `scaledIDFT n (scaledDFT n v) = v` for `1 ≤ n`. -/
theorem scaledIDFT_scaledDFT {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℂ) :
    scaledIDFT n (scaledDFT n v) = v := by
  have : NeZero n := ⟨by omega⟩
  have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega)))
  ext k
  rw [scaledIDFT_eq_posDFTMatrix_mulVec]
  have hvec : scaledDFT n v = ((Real.sqrt n : ℂ)⁻¹) • (Matrix.dftMatrix n *ᵥ v) := by
    ext l
    exact scaledDFT_eq_dftMatrix_mulVec n v l
  rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hsqrt_ne, one_mul, Matrix.mulVec_mulVec, ← Matrix.conjTranspose_posDFTMatrix,
    Matrix.posDFTMatrix_mul_conjTranspose_self, Matrix.one_mulVec]

private lemma sum_fin_two_mul_zeroPad {n : ℕ} (f : Fin (2 * n) → ℂ)
    (hf : ∀ m : Fin (2 * n), n ≤ (m : ℕ) → f m = 0) :
    ∑ m : Fin (2 * n), f m = ∑ k : Fin n, f (Fin.castLE (by omega) k) := by
  let e : Fin (2 * n) ≃ Fin n × Bool :=
    { toFun := fun m ↦ if h : m.1 < n then (⟨m.1, h⟩, true) else (⟨m.1 - n, by omega⟩, false)
      invFun := fun p ↦ if p.2 then Fin.castLE (by omega) p.1 else ⟨n + p.1.1, by omega⟩
      left_inv := fun m ↦ by
        by_cases h : m.1 < n
        · simp [h, Fin.castLE]
        · simp only [h, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
          apply Fin.ext; dsimp; omega
      right_inv := fun p ↦ by
        rcases p with ⟨k, b⟩
        cases b
        · have hk : ¬ (n + k.1 < n) := by omega
          simp [hk]
        · simp [k.isLt] }
  have hbij : (∑ m : Fin (2 * n), f m) =
      ∑ p : Fin n × Bool, f (if p.2 then Fin.castLE (by omega) p.1 else ⟨n + p.1.1, by omega⟩) := by
    refine Fintype.sum_equiv e f
      (fun p ↦ f (if p.2 then Fin.castLE (by omega) p.1 else ⟨n + p.1.1, by omega⟩)) fun m ↦ ?_
    change f m = f (e.symm (e m))
    rw [e.symm_apply_apply]
  rw [hbij, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib]
  rw [add_comm]
  rw [Finset.sum_eq_zero (fun k _ ↦ hf ⟨n + k.1, by omega⟩ (by simp)), zero_add]

/-- **Even-frequency splitting theorem** (Section II.A): the even frequencies `2 * l` of the
`2 * n`-point DFT of `zeroPad1D v` equal `(1 / 2) * scaledDFT n v l`. -/
theorem scaledDFT_zeroPad1D_even (n : ℕ) (v : Fin n → ℂ) (l : Fin n) :
    scaledDFT (2 * n) (zeroPad1D v) (evenIdx l) = (1 / 2 : ℂ) * scaledDFT n v l := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact l.elim0
  · rw [scaledDFT_def, scaledDFT_def,
      sum_fin_two_mul_zeroPad _ (fun m hm ↦ by simp [zeroPad1D_of_ge v hm])]
    have h2n : (((2 * n : ℕ) : ℂ)⁻¹) = (1 / 2 : ℂ) * ((n : ℂ)⁻¹) := by
      push_cast
      field_simp
    rw [h2n, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zeroPad1D_castLE]
    congr 2
    simp only [evenIdx, Fin.val_castLE, Nat.cast_mul, Nat.cast_ofNat]
    field_simp

/-- **Odd-frequency splitting theorem** (Section II.A): the odd frequencies `2 * l + 1` of the
`2 * n`-point DFT of `zeroPad1D v` equal `(1 / 2) * scaledDFT n (phaseShiftDiag n *ᵥ v) l`. -/
theorem scaledDFT_zeroPad1D_odd (n : ℕ) (v : Fin n → ℂ) (l : Fin n) :
    scaledDFT (2 * n) (zeroPad1D v) (oddIdx l) =
      (1 / 2 : ℂ) * scaledDFT n (phaseShiftDiag n *ᵥ v) l := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact l.elim0
  · rw [scaledDFT_def, scaledDFT_def,
      sum_fin_two_mul_zeroPad _ (fun m hm ↦ by simp [zeroPad1D_of_ge v hm])]
    have h2n : (((2 * n : ℕ) : ℂ)⁻¹) = (1 / 2 : ℂ) * ((n : ℂ)⁻¹) := by
      push_cast
      field_simp
    rw [h2n, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zeroPad1D_castLE, phaseShiftDiag_mulVec_apply, phaseShiftEntry_def]
    have hexp :
        Complex.exp (-2 * Real.pi * Complex.I * ((oddIdx l : Fin (2 * n)) : ℂ) *
            ((Fin.castLE (by omega) k : Fin (2 * n)) : ℂ) / ((2 * n : ℕ) : ℂ)) =
          Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (n : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (n : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [oddIdx, Fin.val_castLE, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
      ring
    rw [hexp]
    ring

/-- Sum of even and odd frequency components of `scaledDFT (2 * n) (zeroPad1D v)`
(Section II.A, line 195). -/
theorem scaledDFT_zeroPad1D_pair_sum (n : ℕ) (v : Fin n → ℂ) (l : Fin n) :
    scaledDFT (2 * n) (zeroPad1D v) (evenIdx l) +
        scaledDFT (2 * n) (zeroPad1D v) (oddIdx l) =
      (1 / 2 : ℂ) * (scaledDFT n v l + scaledDFT n (phaseShiftDiag n *ᵥ v) l) := by
  rw [scaledDFT_zeroPad1D_even, scaledDFT_zeroPad1D_odd, mul_add]

private lemma sqrt_two_mul_cast (n : ℕ) :
    (Real.sqrt (2 * n : ℕ) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt n : ℂ) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul zero_le_two, Complex.ofReal_mul]

private lemma dftMatrix_zeroPad1D_aux (n : ℕ) (hn : 0 < n) (v : Fin n → ℂ) (idx : Fin (2 * n))
    (u : Fin n → ℂ) (l : Fin n)
    (hscaled : scaledDFT (2 * n) (zeroPad1D v) idx = (1 / 2 : ℂ) * scaledDFT n u l) :
    (Matrix.dftMatrix (2 * n) *ᵥ zeroPad1D v) idx =
      ((Real.sqrt 2 : ℂ)⁻¹) * (Matrix.dftMatrix n *ᵥ u) l := by
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have hsqrtn_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))
  rw [scaledDFT_eq_dftMatrix_mulVec, scaledDFT_eq_dftMatrix_mulVec,
    sqrt_two_mul_cast n, mul_inv] at hscaled
  have hhalf : (1 / 2 : ℂ) = ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [hhalf] at hscaled
  calc
    (Matrix.dftMatrix (2 * n) *ᵥ zeroPad1D v) idx
        = ((Real.sqrt 2 : ℂ) * (Real.sqrt n : ℂ)) *
            (((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
              (Matrix.dftMatrix (2 * n) *ᵥ zeroPad1D v) idx) := by
          field_simp [hsqrt2_ne, hsqrtn_ne]
    _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt n : ℂ)) *
          (((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            ((Real.sqrt n : ℂ)⁻¹ * (Matrix.dftMatrix n *ᵥ u) l)) := by
        rw [mul_comm (Real.sqrt n : ℂ)⁻¹ (Real.sqrt 2 : ℂ)⁻¹, hscaled]
    _ = ((Real.sqrt 2 : ℂ)⁻¹) * (Matrix.dftMatrix n *ᵥ u) l := by
        field_simp [hsqrt2_ne, hsqrtn_ne]

/-- Unitary `Matrix.dftMatrix` even-frequency splitting identity. -/
theorem dftMatrix_zeroPad1D_even (n : ℕ) (v : Fin n → ℂ) (l : Fin n) :
    (Matrix.dftMatrix (2 * n) *ᵥ zeroPad1D v) (evenIdx l) =
      ((Real.sqrt 2 : ℂ)⁻¹) * (Matrix.dftMatrix n *ᵥ v) l := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact l.elim0
  · exact dftMatrix_zeroPad1D_aux n hn v (evenIdx l) v l (scaledDFT_zeroPad1D_even n v l)

/-- Unitary `Matrix.dftMatrix` odd-frequency splitting identity. -/
theorem dftMatrix_zeroPad1D_odd (n : ℕ) (v : Fin n → ℂ) (l : Fin n) :
    (Matrix.dftMatrix (2 * n) *ᵥ zeroPad1D v) (oddIdx l) =
      ((Real.sqrt 2 : ℂ)⁻¹) * (Matrix.dftMatrix n *ᵥ (phaseShiftDiag n *ᵥ v)) l := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact l.elim0
  · exact dftMatrix_zeroPad1D_aux n hn v (oddIdx l) (phaseShiftDiag n *ᵥ v) l
      (scaledDFT_zeroPad1D_odd n v l)

/-! ### 4. Inverse DFT branch merging (`mrgBrn`) and line 204 merge-order counterexample -/

/-- Physical-space branch merge operation `mrgBrn(v_even, v_odd) = (1 / 2) • (v_even + Pᴴ v_odd)`
used in Algorithm 1 (line 228; cf. line 259). -/
noncomputable def mergeBranch1D (n : ℕ) (vEven vOdd : Fin n → ℂ) : Fin n → ℂ :=
  (1 / 2 : ℂ) • (vEven + invPhaseShiftDiag n *ᵥ vOdd)

theorem mergeBranch1D_apply (n : ℕ) (vEven vOdd : Fin n → ℂ) (k : Fin n) :
    mergeBranch1D n vEven vOdd k =
      (1 / 2 : ℂ) * (vEven k + invPhaseShiftEntry n k * vOdd k) := by
  simp [mergeBranch1D]

private lemma sum_fin_two_mul_even_odd {n : ℕ} (f : Fin (2 * n) → ℂ) :
    ∑ m : Fin (2 * n), f m =
      (∑ l : Fin n, f (evenIdx l)) + ∑ l : Fin n, f (oddIdx l) := by
  let e : Fin (2 * n) ≃ Fin n × Bool :=
    { toFun := fun m ↦
        (⟨m.1 / 2, Nat.div_lt_of_lt_mul (by have hm := m.isLt; omega)⟩, decide (m.1 % 2 = 0))
      invFun := fun p ↦ if p.2 then evenIdx p.1 else oddIdx p.1
      left_inv := fun m ↦ by
        by_cases hm : m.1 % 2 = 0
        · simp only [hm, decide_true, ↓reduceIte, evenIdx]
          apply Fin.ext; dsimp; omega
        · simp only [hm, decide_false, ↓reduceIte, Bool.false_eq_true, oddIdx]
          apply Fin.ext; dsimp; omega
      right_inv := fun p ↦ by
        rcases p with ⟨l, b⟩
        cases b
        · have h1 : (2 * l.1 + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * l.1 + 1) / 2 = l.1 := by omega
          simp only [oddIdx, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Prod.ext (Fin.ext h2) rfl
        · have h1 : (2 * l.1) % 2 = 0 := by omega
          have h2 : (2 * l.1) / 2 = l.1 := by omega
          simp only [evenIdx, h1, decide_true, ↓reduceIte]
          exact Prod.ext (Fin.ext h2) rfl }
  have hbij : (∑ m : Fin (2 * n), f m) =
      ∑ p : Fin n × Bool, f (if p.2 then evenIdx p.1 else oddIdx p.1) := by
    refine Fintype.sum_equiv e f (fun p ↦ f (if p.2 then evenIdx p.1 else oddIdx p.1)) fun m ↦ ?_
    change f m = f (e.symm (e m))
    rw [e.symm_apply_apply]
  rw [hbij, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib]

/-- **Inverse DFT branch merging identity** (Section II.A): projecting the `2 * n`-point inverse
DFT of `interleave1D uEven uOdd` onto its first `n` indices yields
`scaledIDFT n uEven + invPhaseShiftDiag n *ᵥ scaledIDFT n uOdd`. -/
theorem projFirstHalf_scaledIDFT_interleave (n : ℕ) (uEven uOdd : Fin n → ℂ) :
    projFirstHalf (scaledIDFT (2 * n) (interleave1D uEven uOdd)) =
      scaledIDFT n uEven + invPhaseShiftDiag n *ᵥ scaledIDFT n uOdd := by
  ext k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact k.elim0
  · simp only [projFirstHalf_apply, Pi.add_apply, scaledIDFT_def,
      invPhaseShiftDiag_mulVec_apply, invPhaseShiftEntry_def]
    rw [sum_fin_two_mul_even_odd]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [interleave1D_evenIdx]
      congr 1
      simp only [evenIdx, Fin.val_castLE, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [interleave1D_oddIdx]
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * ((oddIdx l : Fin (2 * n)) : ℂ) *
              ((Fin.castLE (by omega) k : Fin (2 * n)) : ℂ) / ((2 * n : ℕ) : ℂ)) =
            Complex.exp (Complex.I * Real.pi * (k : ℂ) / (n : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (k : ℂ) / (n : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [oddIdx, Fin.val_castLE, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp
        ring
      rw [hexp]
      ring

/-- Physical-space branch merge identity connecting `scaledIDFT (2 * n)` on half-scaled
interleaved spectra `(1 / 2) • interleave1D (scaledDFT n vEven) (scaledDFT n vOdd)` directly
to `mergeBranch1D n vEven vOdd` (for `1 ≤ n`). -/
theorem projFirstHalf_scaledIDFT_interleave_half {n : ℕ} (hn : 1 ≤ n)
    (vEven vOdd : Fin n → ℂ) :
    projFirstHalf (scaledIDFT (2 * n)
        ((1 / 2 : ℂ) • interleave1D (scaledDFT n vEven) (scaledDFT n vOdd))) =
      mergeBranch1D n vEven vOdd := by
  ext k
  have hlin : scaledIDFT (2 * n)
      ((1 / 2 : ℂ) • interleave1D (scaledDFT n vEven) (scaledDFT n vOdd)) =
      (1 / 2 : ℂ) • scaledIDFT (2 * n) (interleave1D (scaledDFT n vEven) (scaledDFT n vOdd)) := by
    ext m
    simp [scaledIDFT_def, Finset.mul_sum, mul_assoc]
  rw [projFirstHalf_apply, hlin, Pi.smul_apply, smul_eq_mul]
  have hproj := congrFun
    (projFirstHalf_scaledIDFT_interleave n (scaledDFT n vEven) (scaledDFT n vOdd)) k
  rw [projFirstHalf_apply] at hproj
  rw [hproj, scaledIDFT_scaledDFT hn vEven, scaledIDFT_scaledDFT hn vOdd]
  rfl

/-- Unitary `Matrix.posDFTMatrix` branch merging identity. -/
theorem projFirstHalf_posDFTMatrix_interleave (n : ℕ) (uEven uOdd : Fin n → ℂ) :
    projFirstHalf (Matrix.posDFTMatrix (2 * n) *ᵥ interleave1D uEven uOdd) =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (Matrix.posDFTMatrix n *ᵥ uEven +
          invPhaseShiftDiag n *ᵥ (Matrix.posDFTMatrix n *ᵥ uOdd)) := by
  ext k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact k.elim0
  · have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
    have hsqrtn_ne : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))
    have h := congrFun (projFirstHalf_scaledIDFT_interleave n uEven uOdd) k
    simp only [projFirstHalf_apply, Pi.add_apply, scaledIDFT_eq_posDFTMatrix_mulVec,
      invPhaseShiftDiag_mulVec_apply, sqrt_two_mul_cast n] at h
    simp only [projFirstHalf_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      invPhaseShiftDiag_mulVec_apply]
    calc
      (Matrix.posDFTMatrix (2 * n) *ᵥ interleave1D uEven uOdd) (Fin.castLE (by omega) k)
          = ((Real.sqrt 2 : ℂ) * (Real.sqrt n : ℂ))⁻¹ *
              (((Real.sqrt 2 : ℂ) * (Real.sqrt n : ℂ)) *
                (Matrix.posDFTMatrix (2 * n) *ᵥ interleave1D uEven uOdd)
                  (Fin.castLE (by omega) k)) := by
            field_simp [hsqrt2_ne, hsqrtn_ne]
      _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt n : ℂ))⁻¹ *
            ((Real.sqrt n : ℂ) * (Matrix.posDFTMatrix n *ᵥ uEven) k +
              invPhaseShiftEntry n k *
                ((Real.sqrt n : ℂ) * (Matrix.posDFTMatrix n *ᵥ uOdd) k)) := by
          rw [h]
      _ = (Real.sqrt 2 : ℂ)⁻¹ *
            ((Matrix.posDFTMatrix n *ᵥ uEven) k +
              invPhaseShiftEntry n k * (Matrix.posDFTMatrix n *ᵥ uOdd) k) := by
          field_simp [hsqrt2_ne, hsqrtn_ne]

/-- Counterexample (`n = 2`, `vEven = ![0, 0]`, `vOdd = ![1, 0]`) showing that the literal
formula `𝓕⁻¹((1 / 2) * (𝓕(vEven) + Pᴴ 𝓕(vOdd)))` printed in the unnumbered display on line 204
of Section II.A (with `𝓕⁻¹` outside `Pᴴ`) does not agree with `mergeBranch1D 2 vEven vOdd`. -/
theorem errata_eq204_counterexample :
    let vEven : Fin 2 → ℂ := ![0, 0]
    let vOdd : Fin 2 → ℂ := ![1, 0]
    scaledIDFT 2 ((1 / 2 : ℂ) • (scaledDFT 2 vEven + invPhaseShiftDiag 2 *ᵥ scaledDFT 2 vOdd)) ≠
      mergeBranch1D 2 vEven vOdd := by
  intro vEven vOdd heq
  have h1 := congrFun heq ⟨1, by omega⟩
  simp only [scaledIDFT_def, scaledDFT_def, mergeBranch1D_apply, invPhaseShiftDiag_mulVec_apply,
    invPhaseShiftEntry_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_two,
    vEven, vOdd, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one] at h1
  norm_num at h1
  have hexp_half : Complex.exp (Complex.I * Real.pi / 2) = Complex.I := by
    rw [show Complex.I * Real.pi / 2 = (Real.pi / 2 : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp
  have hexp_pi : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
    rw [show 2 * Real.pi * Complex.I / 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  rw [hexp_half, hexp_pi] at h1
  have hIm := congrArg Complex.im h1
  simp at hIm

/-! ### 5. Palindromic and anti-palindromic Fourier reflection symmetries -/

/-- A vector `v : Fin n → α` is **palindromic** (circulant-symmetric) if `v (n - i) = v i`
for every `1 ≤ i < n`. -/
def IsPalindromicVec {n : ℕ} {α : Type*} (v : Fin n → α) : Prop :=
  ∀ (i : Fin n) (hi : 1 ≤ (i : ℕ)), v ⟨n - i, by omega⟩ = v i

/-- A vector `v : Fin n → α` is **anti-palindromic** (circulant skew-symmetric) if
`v (n - i) = -v i` for every `1 ≤ i < n`. -/
def IsAntiPalindromicVec {n : ℕ} {α : Type*} [Neg α] (v : Fin n → α) : Prop :=
  ∀ (i : Fin n) (hi : 1 ≤ (i : ℕ)), v ⟨n - i, by omega⟩ = -v i

private lemma sum_fin_split_zero {n : ℕ} (hn : 0 < n) (f : Fin n → ℂ) :
    ∑ k : Fin n, f k =
      f ⟨0, hn⟩ + ∑ m ∈ Finset.Ico 1 n, if hm : m < n then f ⟨m, hm⟩ else 0 := by
  have h1 : ∑ k : Fin n, f k =
      ∑ m ∈ Finset.range n, if hm : m < n then f ⟨m, hm⟩ else 0 := by
    refine Finset.sum_bij (fun k _ ↦ k.1) (fun k _ ↦ Finset.mem_range.mpr k.2)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ ↦ by simp)
  rw [h1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
  simp [hn]

private lemma sum_Ico_reflect (n : ℕ) (g : ℕ → ℂ) :
    ∑ m ∈ Finset.Ico 1 n, g (n - m) = ∑ m ∈ Finset.Ico 1 n, g m := by
  refine Finset.sum_bij (fun m _ ↦ n - m) (fun m hm ↦ ?_) (fun a ha b hb h ↦ ?_)
    (fun b hb ↦ ⟨n - b, ?_, by simp only [Finset.mem_Ico] at hb; omega⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Ico] at hm ⊢; omega
  · simp only [Finset.mem_Ico] at ha hb; omega
  · simp only [Finset.mem_Ico] at hb ⊢; omega

private lemma exp_fourier_reflect (n i m : ℕ) (hn : 0 < n) (hi : i < n) (hm : m < n) :
    Complex.exp (-2 * Real.pi * Complex.I * ((n - i : ℕ) : ℂ) * (m : ℂ) / (n : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * ((n - m : ℕ) : ℂ) / (n : ℂ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Nat.cast_sub (le_of_lt hi), Nat.cast_sub (le_of_lt hm)]
  have hdiff :
      -2 * Real.pi * Complex.I * ((n : ℂ) - (i : ℂ)) * (m : ℂ) / (n : ℂ) =
        -2 * Real.pi * Complex.I * (i : ℂ) * ((n : ℂ) - (m : ℂ)) / (n : ℂ) +
          ((i - m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hn_ne]
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Symmetric Fourier reflection theorem** (Section II.C, correcting line 434): if `v` is
palindromic (`v_{n-i} = v_i` for `1 ≤ i < n`), then its DFT `f = scaledDFT n v` is also
palindromic (`f_{n-i} = f_i` for `1 ≤ i < n`). -/
theorem scaledDFT_palindromic_reflection {n : ℕ} {v : Fin n → ℂ} (hv : IsPalindromicVec v) :
    IsPalindromicVec (scaledDFT n v) := by
  intro i hi
  have hn : 0 < n := by omega
  simp only [scaledDFT_def]
  congr 1
  rw [sum_fin_split_zero hn, sum_fin_split_zero hn]
  congr 1
  · simp
  · rw [← sum_Ico_reflect n
      (fun m ↦ if hm : m < n then v ⟨m, hm⟩ *
        Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (m : ℂ) / (n : ℂ)) else 0)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Ico] at hm
    have hm_lt : m < n := hm.2
    have hnm_lt : n - m < n := by omega
    simp only [hm_lt, hnm_lt, ↓reduceDIte]
    rw [hv ⟨m, hm_lt⟩ hm.1, exp_fourier_reflect n i.1 m hn i.2 hm_lt]

/-- **Anti-symmetric Fourier reflection theorem** (Section II.C, correcting line 437): if `v` is
anti-palindromic (`v_{n-i} = -v_i` for `1 ≤ i < n`), then its DFT `f = scaledDFT n v`
satisfies `f_{n-i} = -f_i + 2 * f_0` for `1 ≤ i < n`. -/
theorem scaledDFT_antiPalindromic_reflection {n : ℕ} {v : Fin n → ℂ}
    (hv : IsAntiPalindromicVec v) (i : Fin n) (hi : 1 ≤ (i : ℕ)) :
    scaledDFT n v ⟨n - i, by omega⟩ =
      -scaledDFT n v i + 2 * scaledDFT n v ⟨0, by omega⟩ := by
  have hn : 0 < n := by omega
  simp only [scaledDFT_def]
  have h0 : ∀ k : Fin n,
      v k * Complex.exp (-2 * Real.pi * Complex.I * ((⟨0, hn⟩ : Fin n) : ℂ) * (k : ℂ) / (n : ℂ)) =
        v k := by
    intro k
    simp
  simp only [h0]
  rw [sum_fin_split_zero hn (fun k ↦ v k *
      Complex.exp (-2 * Real.pi * Complex.I * ((⟨n - i, by omega⟩ : Fin n) : ℂ) * (k : ℂ) /
        (n : ℂ))),
    sum_fin_split_zero hn (fun k ↦ v k *
      Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (k : ℂ) / (n : ℂ))),
    sum_fin_split_zero hn v]
  have h_ico :
      (∑ m ∈ Finset.Ico 1 n,
        if hm : m < n then
          v ⟨m, hm⟩ *
            Complex.exp (-2 * Real.pi * Complex.I * ((⟨n - i, by omega⟩ : Fin n) : ℂ) *
              (m : ℂ) / (n : ℂ))
        else 0) =
      -(∑ m ∈ Finset.Ico 1 n,
        if hm : m < n then
          v ⟨m, hm⟩ * Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (m : ℂ) / (n : ℂ))
        else 0) := by
    rw [← Finset.sum_neg_distrib, ← sum_Ico_reflect n
      (fun m ↦ -(if hm : m < n then
        v ⟨m, hm⟩ * Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (m : ℂ) / (n : ℂ))
      else 0))]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Ico] at hm
    have hm_lt : m < n := hm.2
    have hnm_lt : n - m < n := by omega
    simp only [hm_lt, hnm_lt, ↓reduceDIte]
    rw [hv ⟨m, hm_lt⟩ hm.1, exp_fourier_reflect n i.1 m hn i.2 hm_lt]
    ring
  have h_ico_v :
      (∑ m ∈ Finset.Ico 1 n, if hm : m < n then v ⟨m, hm⟩ else 0) = 0 := by
    have hneg :
        (∑ m ∈ Finset.Ico 1 n, if hm : m < n then v ⟨m, hm⟩ else 0) =
          -(∑ m ∈ Finset.Ico 1 n, if hm : m < n then v ⟨m, hm⟩ else 0) := by
      rw [← Finset.sum_neg_distrib, ← sum_Ico_reflect n
        (fun m ↦ -(if hm : m < n then v ⟨m, hm⟩ else 0))]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_Ico] at hm
      have hm_lt : m < n := hm.2
      have hnm_lt : n - m < n := by omega
      simp only [hm_lt, hnm_lt, ↓reduceDIte, hv ⟨m, hm_lt⟩ hm.1, neg_neg]
    have h2 : (2 : ℂ) * (∑ m ∈ Finset.Ico 1 n, if hm : m < n then v ⟨m, hm⟩ else 0) = 0 := by
      rw [two_mul]
      nth_rw 1 [hneg]
      exact neg_add_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [h_ico, h_ico_v]
  simp only [CharP.cast_eq_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, add_zero]
  ring

/-- Counterexample (`n = 6`, `v = ![0, 0, 0, 1, 0, 0]`) showing that a palindromic vector does not
satisfy the half-periodicity `f_i = f_{n/2 + i}` printed in Section II.C line 434. -/
theorem errata_symm_halfShift_counterexample :
    let v : Fin 6 → ℂ := ![0, 0, 0, 1, 0, 0]
    IsPalindromicVec v ∧
      scaledDFT 6 v ⟨1, by omega⟩ ≠ scaledDFT 6 v ⟨3 + 1, by omega⟩ := by
  intro v
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases i with ⟨k, hk⟩
    have hk1 : 1 ≤ k := hi
    have hcase : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro heq
    have hsum : ∀ l : Fin 6, scaledDFT 6 v l =
        ((6 : ℂ)⁻¹) * Complex.exp (-2 * Real.pi * Complex.I * (l : ℂ) * (3 : ℂ) / (6 : ℂ)) := by
      intro l
      rw [scaledDFT_def, Fin.sum_univ_six]
      have hv0 : v 0 = 0 := rfl
      have hv1 : v 1 = 0 := rfl
      have hv2 : v 2 = 0 := rfl
      have hv3 : v 3 = 1 := rfl
      have hv4 : v 4 = 0 := rfl
      have hv5 : v 5 = 0 := rfl
      rw [hv0, hv1, hv2, hv3, hv4, hv5]
      simp
    rw [hsum ⟨1, by omega⟩, hsum ⟨3 + 1, by omega⟩] at heq
    have hval1 : ((⟨1, by omega⟩ : Fin 6) : ℂ) = 1 := by norm_num
    have hval4 : ((⟨3 + 1, by omega⟩ : Fin 6) : ℂ) = 4 := by norm_num
    rw [hval1, hval4] at heq
    have hL : -2 * Real.pi * Complex.I * 1 * 3 / 6 = -(Real.pi * Complex.I) := by ring
    have hR : -2 * Real.pi * Complex.I * 4 * 3 / 6 =
        ((-2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hL, hR, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I] at heq
    norm_num at heq

/-- Counterexample (`n = 4`, `v = ![1, 0, 0, 0]`) showing that an anti-palindromic vector does
not satisfy `f_{i + n/2} = -f_i - 2 f_0` printed in Section II.C line 437. -/
theorem errata_skewSymm_halfShift_counterexample :
    let v : Fin 4 → ℂ := ![1, 0, 0, 0]
    IsAntiPalindromicVec v ∧
      scaledDFT 4 v ⟨1 + 2, by omega⟩ ≠
        -scaledDFT 4 v ⟨1, by omega⟩ - 2 * scaledDFT 4 v ⟨0, by omega⟩ := by
  intro v
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases i with ⟨k, hk⟩
    have hk1 : 1 ≤ k := hi
    have hcase : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcase with rfl | rfl | rfl <;> simp [v]
  · intro heq
    have hsum : ∀ l : Fin 4, scaledDFT 4 v l = (4 : ℂ)⁻¹ := by
      intro l
      rw [scaledDFT_def, Fin.sum_univ_four]
      have hv0 : v 0 = 1 := rfl
      have hv1 : v 1 = 0 := rfl
      have hv2 : v 2 = 0 := rfl
      have hv3 : v 3 = 0 := rfl
      rw [hv0, hv1, hv2, hv3]
      simp
    rw [hsum ⟨1 + 2, by omega⟩, hsum ⟨1, by omega⟩, hsum ⟨0, by omega⟩] at heq
    norm_num at heq

end Papers.arxiv_2406_17981
