module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2402_13090.CirculantEmbedding

/-!
# DFT-Based Spectral Factorization and Matrix-Free Block Hankel Multiplication

This module formalizes the discrete Fourier transform (DFT) spectral factorization and three-step
matrix-free Hankel matrix-vector evaluation from Section 3 (`\label{sec:dft}`, `main.tex`, lines
244–260) of Philipp Schmitz, Manuel Schaller, Matthias Voigt, and Karl Worthmann, *"Fast and
memory-efficient optimization for large-scale data-driven predictive control"*
(`arXiv:2402.13090v1`):

1. **Fourier matrix, Kronecker lift, and spectral factorization**: `fourierMatrix`,
   `liftedFourierMatrix` ($\widetilde{F} = F \otimes I_d$), `dftSymbolVec`, and `dftSymbolDiag`,
   proving orthogonality (`fourierMatrix_mul_conjTranspose`, `conjTranspose_mul_fourierMatrix`),
   explicit inversion (`isUnit_fourierMatrix`, `inv_fourierMatrix`, `inv_fourierMatrix_mulVec`),
   the main DFT factorization $C = \widetilde{F} \Lambda F^{-1}$
   (`circulantBlockToeplitz_map_ofReal_eq`), and its adjoint counterpart
   (`transpose_circulantBlockToeplitz_map_ofReal_eq`).
2. **Matrix-free DFT matrix-vector products and concrete witness**: `dftHankelMulVec` and
   `dftHankelTransposeMulVec`, proved equal to `blockHankel L w *ᵥ z`
   (`dftHankelMulVec_eq_blockHankel_mulVec`) and `(blockHankel L w)ᵀ *ᵥ y`
   (`dftHankelTransposeMulVec_eq_transpose_mulVec`), together with a concrete $N = 3, d = 2,
   L = 2$ non-vacuity witness (`dftWitness_combined_mulVec`).

## Main declarations

- `Papers.«arxiv-2402.13090».fourierMatrix`, `Papers.«arxiv-2402.13090».liftedFourierMatrix`,
  `Papers.«arxiv-2402.13090».dftSymbolVec`, `Papers.«arxiv-2402.13090».dftSymbolDiag`,
  `Papers.«arxiv-2402.13090».fourierMatrix_mul_conjTranspose`,
  `Papers.«arxiv-2402.13090».conjTranspose_mul_fourierMatrix`,
  `Papers.«arxiv-2402.13090».isUnit_fourierMatrix`, `Papers.«arxiv-2402.13090».inv_fourierMatrix`,
  `Papers.«arxiv-2402.13090».inv_fourierMatrix_mulVec`,
  `Papers.«arxiv-2402.13090».circulantBlockToeplitz_map_ofReal_eq`,
  `Papers.«arxiv-2402.13090».transpose_circulantBlockToeplitz_map_ofReal_eq`.
- `Papers.«arxiv-2402.13090».dftHankelMulVec`,
  `Papers.«arxiv-2402.13090».dftHankelTransposeMulVec`,
  `Papers.«arxiv-2402.13090».dftHankelMulVec_eq_blockHankel_mulVec`,
  `Papers.«arxiv-2402.13090».dftHankelTransposeMulVec_eq_transpose_mulVec`,
  `Papers.«arxiv-2402.13090».dftWitness_combined_mulVec`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`), Section 3 (`\label{sec:dft}`):
- DFT factorization $C = \widetilde{F} \Lambda F^{-1}$ (`main.tex:244–257`): `fourierMatrix`,
  `liftedFourierMatrix`, `dftSymbolVec`, `dftSymbolDiag`, `inv_fourierMatrix`,
  `inv_fourierMatrix_mulVec`, `circulantBlockToeplitz_map_ofReal_eq`,
  `transpose_circulantBlockToeplitz_map_ofReal_eq`.
- Three-step matrix-free evaluation (`main.tex:258–260`): `dftHankelMulVec`,
  `dftHankelTransposeMulVec`, `dftHankelMulVec_eq_blockHankel_mulVec`,
  `dftHankelTransposeMulVec_eq_transpose_mulVec`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

open Matrix
open scoped Kronecker

/-! ### 1. Fourier matrix, Kronecker lift, spectral symbol, and DFT factorization -/

section DFTFactorization

/-- Unnormalized $N \times N$ discrete Fourier transform matrix
$F = [\exp(-2\pi \mathrm{i} k j / N)]_{k,j = 0,\dots,N-1}$. -/
noncomputable def fourierMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k j ↦
    Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ))

/-- Definitional characterization of `fourierMatrix`. -/
theorem fourierMatrix_def (N : ℕ) :
    fourierMatrix N = Matrix.of fun k j ↦
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)) :=
  rfl

@[simp, grind =]
lemma fourierMatrix_apply (N : ℕ) (k j : Fin N) :
    fourierMatrix N k j =
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)) :=
  rfl

/-- Symmetry of the DFT matrix: `(fourierMatrix N)ᵀ = fourierMatrix N`. -/
@[simp]
theorem fourierMatrix_transpose (N : ℕ) : (fourierMatrix N)ᵀ = fourierMatrix N := by
  ext k j
  simp only [transpose_apply, fourierMatrix_apply]
  congr 1
  ring

/-- Kronecker-lifted Fourier matrix $\widetilde{F} = F \otimes I_d$ on
$\mathrm{Fin}\,N \times \mathrm{Fin}\,d$. -/
noncomputable def liftedFourierMatrix (N d : ℕ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ :=
  fourierMatrix N ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Definitional characterization of `liftedFourierMatrix`. -/
theorem liftedFourierMatrix_def (N d : ℕ) :
    liftedFourierMatrix N d = fourierMatrix N ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) :=
  rfl

@[simp, grind =]
lemma liftedFourierMatrix_apply (N d : ℕ) (p q : Fin N × Fin d) :
    liftedFourierMatrix N d p q = if p.2 = q.2 then fourierMatrix N p.1 q.1 else 0 := by
  simp [liftedFourierMatrix_def, Matrix.one_apply]

/-- Action of `liftedFourierMatrix N d` on a vector applies `fourierMatrix N` separately across
each channel $r \in \mathrm{Fin}\,d$. -/
theorem liftedFourierMatrix_mulVec (N d : ℕ) (v : Fin N × Fin d → ℂ) (k : Fin N) (r : Fin d) :
    (liftedFourierMatrix N d *ᵥ v) (k, r) = ∑ p : Fin N, fourierMatrix N k p * v (p, r) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_eq_single r]
  · simp
  · intro s hs
    simp [hs.symm]

/-- Spectral symbol vector $\Lambda = \widetilde{F} w_{\mathrm{shift}}$ computed as the blockwise
DFT of `shiftedSignal L w`. -/
noncomputable def dftSymbolVec {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ) :
    Fin N × Fin d → ℂ :=
  liftedFourierMatrix N d *ᵥ fun (p, r) ↦ ((shiftedSignal L w p r : ℝ) : ℂ)

/-- Definitional characterization of `dftSymbolVec`. -/
theorem dftSymbolVec_def {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ) :
    dftSymbolVec L w =
      liftedFourierMatrix N d *ᵥ fun (p, r) ↦ ((shiftedSignal L w p r : ℝ) : ℂ) :=
  rfl

/-- Entrywise evaluation of `dftSymbolVec L w` at frequency $k \in \mathrm{Fin}\,N$ and channel
$r \in \mathrm{Fin}\,d$. -/
theorem dftSymbolVec_apply {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ)
    (k : Fin N) (r : Fin d) :
    dftSymbolVec L w (k, r) =
      ∑ p : Fin N, fourierMatrix N k p * ((shiftedSignal L w p r : ℝ) : ℂ) :=
  liftedFourierMatrix_mulVec N d _ k r

/-- Block-diagonal spectral symbol matrix $\Lambda = \mathrm{diag}(\Lambda_0, \dots, \Lambda_{N-1})
\in \mathbb{C}^{(N \times d) \times N}$ with $d \times 1$ column blocks $\Lambda_k$. -/
noncomputable def dftSymbolDiag {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ) :
    Matrix (Fin N × Fin d) (Fin N) ℂ :=
  Matrix.of fun (k, r) j ↦ if k = j then dftSymbolVec L w (k, r) else 0

/-- Definitional characterization of `dftSymbolDiag`. -/
theorem dftSymbolDiag_def {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ) :
    dftSymbolDiag L w = Matrix.of fun (k, r) j ↦ if k = j then dftSymbolVec L w (k, r) else 0 :=
  rfl

@[simp, grind =]
lemma dftSymbolDiag_apply {N d : ℕ} [NeZero N] (L : ℕ) (w : Fin N → Fin d → ℝ)
    (p : Fin N × Fin d) (j : Fin N) :
    dftSymbolDiag L w p j = if p.1 = j then dftSymbolVec L w p else 0 :=
  rfl

private lemma sum_exp_fin_eq_ite {N : ℕ} [NeZero N] (m : ℤ) :
    ∑ r : Fin N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r.val : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with hm
  · obtain ⟨q, rfl⟩ := hm
    have h1 (r : Fin N) :
        Complex.exp
          (2 * Real.pi * Complex.I * ((N : ℂ) * (q : ℂ)) * (r.val : ℂ) / (N : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * ((N : ℂ) * (q : ℂ)) * (r.val : ℂ) / (N : ℂ) =
        ((q * (r.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [h1]
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
    have hz_pow (r : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (N : ℂ)) = z ^ r := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmq : (m : ℂ) / (N : ℂ) = (q : ℂ) := mul_left_cancel₀ h2piI <| by linear_combination hq
      exact hm ⟨q, by exact_mod_cast (show (m : ℂ) = (N : ℂ) * (q : ℂ) by rw [← hmq]; field_simp)⟩
    have hzN : z ^ N = 1 := by
      rw [← hz_pow N, show 2 * Real.pi * Complex.I * (m : ℂ) * (N : ℂ) / (N : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [show ∑ r : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r.val : ℂ) / (N : ℂ)) =
        ∑ r ∈ Finset.range N, z ^ r by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ ↦ hz_pow r.1,
      geom_sum_eq hz_ne_one, hzN, sub_self, zero_div]

private lemma fin_dvd_sub_iff {N : ℕ} (i j : Fin N) :
    (N : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ)) ↔ i = j :=
  ⟨fun ⟨q, hq⟩ ↦ Fin.ext <| by
    have hq0 : q = 0 := by nlinarith [Int.ofNat_lt.mpr i.isLt, Int.ofNat_lt.mpr j.isLt]
    rw [hq0, mul_zero] at hq
    omega,
   fun h ↦ by subst h; simp⟩

private lemma fourierMatrix_conj_entry (N : ℕ) (k j : Fin N) :
    starRingEnd ℂ (fourierMatrix N k j) =
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)) := by
  rw [fourierMatrix_apply, ← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

/-- Orthogonality of rows of `fourierMatrix N`: $F F^* = N I_N$ for `NeZero N`. -/
theorem fourierMatrix_mul_conjTranspose (N : ℕ) [NeZero N] :
    fourierMatrix N * (fourierMatrix N)ᴴ = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm (r : Fin N) :
      fourierMatrix N i r * (fourierMatrix N)ᴴ r j =
        Complex.exp (2 * Real.pi * Complex.I * (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℂ) *
          (r.val : ℂ) / (N : ℂ)) := by
    rw [conjTranspose_apply, RCLike.star_def, fourierMatrix_conj_entry, fourierMatrix_apply,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm, sum_exp_fin_eq_ite, fin_dvd_sub_iff]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Orthogonality of columns of `fourierMatrix N`: $F^* F = N I_N$ for `NeZero N`. -/
theorem conjTranspose_mul_fourierMatrix (N : ℕ) [NeZero N] :
    (fourierMatrix N)ᴴ * fourierMatrix N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm (r : Fin N) :
      (fourierMatrix N)ᴴ i r * fourierMatrix N r j =
        Complex.exp (2 * Real.pi * Complex.I * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) *
          (r.val : ℂ) / (N : ℂ)) := by
    rw [conjTranspose_apply, RCLike.star_def, fourierMatrix_conj_entry, fourierMatrix_apply,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm, sum_exp_fin_eq_ite, fin_dvd_sub_iff]
  by_cases hij : i = j <;> simp [hij]

/-- Invertibility of `fourierMatrix N` for `NeZero N`. -/
theorem isUnit_fourierMatrix (N : ℕ) [NeZero N] : IsUnit (fourierMatrix N) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine isUnit_iff_exists_inv.mpr ⟨(1 / (N : ℂ)) • (fourierMatrix N)ᴴ, ?_⟩
  rw [Matrix.mul_smul, fourierMatrix_mul_conjTranspose, smul_smul, one_div,
    inv_mul_cancel₀ hNne, one_smul]

/-- Explicit inverse of `fourierMatrix N`: $F^{-1} = \frac{1}{N} F^*$ for `NeZero N`. -/
theorem inv_fourierMatrix (N : ℕ) [NeZero N] :
    (fourierMatrix N)⁻¹ = (1 / (N : ℂ)) • (fourierMatrix N)ᴴ := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine inv_eq_left_inv ?_
  rw [Matrix.smul_mul, conjTranspose_mul_fourierMatrix, smul_smul, one_div,
    inv_mul_cancel₀ hNne, one_smul]

/-- Inverse DFT matrix-vector action: $F^{-1} v = \frac{1}{N} F^* v$ for `NeZero N`. -/
theorem inv_fourierMatrix_mulVec (N : ℕ) [NeZero N] (v : Fin N → ℂ) :
    (fourierMatrix N)⁻¹ *ᵥ v = (1 / (N : ℂ)) • ((fourierMatrix N)ᴴ *ᵥ v) := by
  rw [inv_fourierMatrix, smul_mulVec]

/-- Row orthogonality of `liftedFourierMatrix N d`: $\widetilde{F} \widetilde{F}^* = N I_{Nd}$. -/
theorem liftedFourierMatrix_mul_conjTranspose (N d : ℕ) [NeZero N] :
    liftedFourierMatrix N d * (liftedFourierMatrix N d)ᴴ =
      (N : ℂ) • (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ) := by
  rw [liftedFourierMatrix_def, conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_kronecker_mul, fourierMatrix_mul_conjTranspose, Matrix.mul_one,
    smul_kronecker, one_kronecker_one]

/-- Column orthogonality of `liftedFourierMatrix N d`:
$\widetilde{F}^* \widetilde{F} = N I_{Nd}$. -/
theorem conjTranspose_mul_liftedFourierMatrix (N d : ℕ) [NeZero N] :
    (liftedFourierMatrix N d)ᴴ * liftedFourierMatrix N d =
      (N : ℂ) • (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ) := by
  rw [liftedFourierMatrix_def, conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_kronecker_mul, conjTranspose_mul_fourierMatrix, Matrix.mul_one,
    smul_kronecker, one_kronecker_one]

private lemma fin_dvd_sub_sub_iff {N : ℕ} [NeZero N] (i j p : Fin N) :
    (N : ℤ) ∣ ((j.val : ℤ) - (i.val : ℤ) - (p.val : ℤ)) ↔ p = j - i := by
  have hmod : ((j - i).val + i.val) % N = j.val := by
    change ((j - i + i : Fin N).val) = j.val
    rw [sub_add_cancel]
  have hdiv : N * (((j - i).val + i.val) / N) + j.val = (j - i).val + i.val := by
    rw [← hmod]
    exact Nat.div_add_mod ((j - i).val + i.val) N
  have hdiff : (j.val : ℤ) - (i.val : ℤ) - (p.val : ℤ) =
      ((j - i).val : ℤ) - (p.val : ℤ) -
        (N : ℤ) * ((((j - i).val + i.val) / N : ℕ) : ℤ) := by
    have hdivZ : (N : ℤ) * ((((j - i).val + i.val) / N : ℕ) : ℤ) + (j.val : ℤ) =
        ((j - i).val : ℤ) + (i.val : ℤ) := by
      exact_mod_cast hdiv
    linarith
  rw [hdiff, dvd_sub_left (dvd_mul_right _ _), fin_dvd_sub_iff, eq_comm]

/-- **Main DFT factorization theorem**: over `ℂ`, the circulant block-Toeplitz matrix $C$
factorizes as $C = \widetilde{F} \Lambda F^{-1}$, where $\widetilde{F} = F \otimes I_d$ and
$\Lambda$ is the block-diagonal spectral symbol `dftSymbolDiag L w`. -/
theorem circulantBlockToeplitz_map_ofReal_eq {N d : ℕ} [NeZero N] (L : ℕ)
    (w : Fin N → Fin d → ℝ) :
    (circulantBlockToeplitz L w).map Complex.ofReal =
      liftedFourierMatrix N d * dftSymbolDiag L w * (fourierMatrix N)⁻¹ := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext ⟨i, r⟩ j
  have hleft (k : Fin N) :
      (liftedFourierMatrix N d * dftSymbolDiag L w) (i, r) k =
        fourierMatrix N i k * dftSymbolVec L w (k, r) := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (k, r)]
    · simp
    · intro ⟨q, s⟩ hqs
      by_cases hqr : q = k
      · have hrs : r ≠ s := fun h ↦ hqs (Prod.ext hqr h.symm)
        simp [hrs]
      · simp [hqr]
  rw [Matrix.mul_apply]
  simp_rw [hleft, dftSymbolVec_apply, inv_fourierMatrix, Matrix.smul_apply, conjTranspose_apply,
    RCLike.star_def, smul_eq_mul]
  calc
    ((circulantBlockToeplitz L w).map Complex.ofReal) (i, r) j
        = ((shiftedSignal L w (j - i) r : ℝ) : ℂ) := by
          rw [Matrix.map_apply, circulantBlockToeplitz_eq_shiftedSignal_sub]
    _ = ∑ p : Fin N,
          ((shiftedSignal L w p r : ℝ) : ℂ) *
            ((1 / (N : ℂ)) * (if (N : ℤ) ∣ ((j.val : ℤ) - (i.val : ℤ) - (p.val : ℤ)) then
              (N : ℂ) else 0)) := by
          simp_rw [fin_dvd_sub_sub_iff i j]
          rw [Fintype.sum_eq_single (j - i)]
          · simp [hNne]
          · intro p hp
            simp [hp]
    _ = ∑ p : Fin N,
          ((shiftedSignal L w p r : ℝ) : ℂ) *
            ((1 / (N : ℂ)) *
              ∑ k : Fin N,
                Complex.exp
                  (2 * Real.pi * Complex.I *
                    ((((j.val : ℤ) - (i.val : ℤ) - (p.val : ℤ) : ℤ) : ℂ)) *
                    (k.val : ℂ) / (N : ℂ))) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          congr 2
          exact (sum_exp_fin_eq_ite (N := N) ((j.val : ℤ) - (i.val : ℤ) - (p.val : ℤ))).symm
    _ = ∑ k : Fin N,
          fourierMatrix N i k *
            (∑ p : Fin N, fourierMatrix N k p * ((shiftedSignal L w p r : ℝ) : ℂ)) *
            ((1 / (N : ℂ)) * starRingEnd ℂ (fourierMatrix N j k)) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          rw [fourierMatrix_conj_entry, fourierMatrix_apply, fourierMatrix_apply]
          have hexp :
              Complex.exp
                  (2 * Real.pi * Complex.I *
                    ((((j.val : ℤ) - (i.val : ℤ) - (p.val : ℤ) : ℤ) : ℂ)) *
                    (k.val : ℂ) / (N : ℂ)) =
                Complex.exp (-2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / (N : ℂ)) *
                  Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (p.val : ℂ) / (N : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          rw [hexp]
          ring

/-- Adjoint DFT factorization theorem: over `ℂ`, the transpose of the circulant block-Toeplitz
matrix $C$ factorizes as $C^\top = \frac{1}{N} F \Lambda^* \widetilde{F}^*$ for `NeZero N`. -/
theorem transpose_circulantBlockToeplitz_map_ofReal_eq {N d : ℕ} [NeZero N] (L : ℕ)
    (w : Fin N → Fin d → ℝ) :
    ((circulantBlockToeplitz L w)ᵀ).map Complex.ofReal =
      (1 / (N : ℂ)) • (fourierMatrix N * (dftSymbolDiag L w)ᴴ * (liftedFourierMatrix N d)ᴴ) := by
  have hconj : ((circulantBlockToeplitz L w)ᵀ).map Complex.ofReal =
      ((circulantBlockToeplitz L w).map Complex.ofReal)ᴴ := by
    ext j ⟨i, r⟩
    simp
  rw [hconj, circulantBlockToeplitz_map_ofReal_eq L w, conjTranspose_mul, conjTranspose_mul,
    inv_fourierMatrix, conjTranspose_smul, conjTranspose_conjTranspose, smul_mul,
    ← Matrix.mul_assoc]
  have hstar : star (1 / (N : ℂ)) = 1 / (N : ℂ) := by simp
  rw [hstar]

end DFTFactorization

/-! ### 2. Matrix-free DFT matrix-vector products and non-vacuity witness -/

section MatrixFreeMulVec

/-- Three-step DFT-based evaluation of $H_L(w_N) z$:
1. zero-pad $z \in \mathbb{R}^{N - L + 1}$ to $v \in \mathbb{C}^N$,
2. evaluate $u = \widetilde{F} \Lambda \left(\frac{1}{N} F^* v\right) \in \mathbb{C}^{Nd}$,
3. truncate $\mathrm{Re}(u)$ to the leading $L$ blocks and apply the row-reversal permutation. -/
noncomputable def dftHankelMulVec {N d : ℕ} [NeZero N] (L : ℕ)
    (w : Fin N → Fin d → ℝ) (z : Fin (N - L + 1) → ℝ) : Fin L × Fin d → ℝ :=
  let v : Fin N → ℂ := fun k ↦ ((colPadMatrix L N *ᵥ z) k : ℂ)
  let u : Fin N × Fin d → ℂ :=
    liftedFourierMatrix N d *ᵥ
      (dftSymbolDiag L w *ᵥ ((1 / (N : ℂ)) • ((fourierMatrix N)ᴴ *ᵥ v)))
  blockReversePerm L d *ᵥ (rowTruncMatrix L N d *ᵥ fun kr ↦ (u kr).re)

/-- Definitional characterization of `dftHankelMulVec`. -/
theorem dftHankelMulVec_def {N d : ℕ} [NeZero N] (L : ℕ)
    (w : Fin N → Fin d → ℝ) (z : Fin (N - L + 1) → ℝ) :
    dftHankelMulVec L w z =
      let v : Fin N → ℂ := fun k ↦ ((colPadMatrix L N *ᵥ z) k : ℂ)
      let u : Fin N × Fin d → ℂ :=
        liftedFourierMatrix N d *ᵥ
          (dftSymbolDiag L w *ᵥ ((1 / (N : ℂ)) • ((fourierMatrix N)ᴴ *ᵥ v)))
      blockReversePerm L d *ᵥ (rowTruncMatrix L N d *ᵥ fun kr ↦ (u kr).re) :=
  rfl

/-- Three-step DFT-based evaluation of $H_L(w_N)^\top y$:
1. permute $y \in \mathbb{R}^{Ld}$ and zero-pad to $u \in \mathbb{C}^{Nd}$,
2. evaluate $v = \frac{1}{N} F \Lambda^* \widetilde{F}^* u \in \mathbb{C}^N$,
3. truncate $\mathrm{Re}(v)$ to the leading $N - L + 1$ entries. -/
noncomputable def dftHankelTransposeMulVec {N d : ℕ} [NeZero N] (L : ℕ)
    (w : Fin N → Fin d → ℝ) (y : Fin L × Fin d → ℝ) : Fin (N - L + 1) → ℝ :=
  let u : Fin N × Fin d → ℂ :=
    fun kr ↦ (((rowTruncMatrix L N d)ᵀ *ᵥ (blockReversePerm L d *ᵥ y)) kr : ℂ)
  let v : Fin N → ℂ :=
    (1 / (N : ℂ)) •
      (fourierMatrix N *ᵥ ((dftSymbolDiag L w)ᴴ *ᵥ ((liftedFourierMatrix N d)ᴴ *ᵥ u)))
  (colPadMatrix L N)ᵀ *ᵥ fun k ↦ (v k).re

/-- Definitional characterization of `dftHankelTransposeMulVec`. -/
theorem dftHankelTransposeMulVec_def {N d : ℕ} [NeZero N] (L : ℕ)
    (w : Fin N → Fin d → ℝ) (y : Fin L × Fin d → ℝ) :
    dftHankelTransposeMulVec L w y =
      let u : Fin N × Fin d → ℂ :=
        fun kr ↦ (((rowTruncMatrix L N d)ᵀ *ᵥ (blockReversePerm L d *ᵥ y)) kr : ℂ)
      let v : Fin N → ℂ :=
        (1 / (N : ℂ)) •
          (fourierMatrix N *ᵥ ((dftSymbolDiag L w)ᴴ *ᵥ ((liftedFourierMatrix N d)ᴴ *ᵥ u)))
      (colPadMatrix L N)ᵀ *ᵥ fun k ↦ (v k).re :=
  rfl

private lemma map_ofReal_mulVec_ofReal {I J : Type*} [Fintype J]
    (M : Matrix I J ℝ) (x : J → ℝ) :
    (fun i ↦ (((M.map Complex.ofReal) *ᵥ (fun j ↦ (x j : ℂ))) i).re) = M *ᵥ x := by
  ext i
  rw [mulVec, dotProduct, mulVec, dotProduct]
  have hsum :
      (∑ j : J, (M i j : ℂ) * (x j : ℂ)) = ((∑ j : J, M i j * x j : ℝ) : ℂ) := by
    push_cast
    rfl
  change (∑ j : J, (M i j : ℂ) * (x j : ℂ)).re = ∑ j : J, M i j * x j
  rw [hsum, Complex.ofReal_re]

/-- Exact agreement between the matrix-free DFT evaluation `dftHankelMulVec` and the direct block
Hankel matrix-vector product `blockHankel L w *ᵥ z` for $1 \le L \le N$. -/
theorem dftHankelMulVec_eq_blockHankel_mulVec {N d L : ℕ} [NeZero N]
    (hL : 1 ≤ L) (hLN : L ≤ N) (w : Fin N → Fin d → ℝ) (z : Fin (N - L + 1) → ℝ) :
    dftHankelMulVec L w z = blockHankel L w *ᵥ z := by
  rw [dftHankelMulVec_def]
  dsimp only
  have hu :
      liftedFourierMatrix N d *ᵥ
          (dftSymbolDiag L w *ᵥ
            ((1 / (N : ℂ)) • ((fourierMatrix N)ᴴ *ᵥ fun k ↦ ((colPadMatrix L N *ᵥ z) k : ℂ)))) =
        (circulantBlockToeplitz L w).map Complex.ofReal *ᵥ
          fun k ↦ ((colPadMatrix L N *ᵥ z) k : ℂ) := by
    rw [← inv_fourierMatrix_mulVec, mulVec_mulVec, mulVec_mulVec,
      ← circulantBlockToeplitz_map_ofReal_eq L w]
  rw [hu, map_ofReal_mulVec_ofReal, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    ← blockHankel_eq_perm_trunc_circulant_pad hL hLN w]

/-- Exact agreement between the adjoint matrix-free DFT evaluation `dftHankelTransposeMulVec` and
the transposed block Hankel matrix-vector product `(blockHankel L w)ᵀ *ᵥ y` for $1 \le L \le N$. -/
theorem dftHankelTransposeMulVec_eq_transpose_mulVec {N d L : ℕ} [NeZero N]
    (hL : 1 ≤ L) (hLN : L ≤ N) (w : Fin N → Fin d → ℝ) (y : Fin L × Fin d → ℝ) :
    dftHankelTransposeMulVec L w y = (blockHankel L w)ᵀ *ᵥ y := by
  rw [dftHankelTransposeMulVec_def]
  dsimp only
  have hv :
      (1 / (N : ℂ)) •
          (fourierMatrix N *ᵥ ((dftSymbolDiag L w)ᴴ *ᵥ ((liftedFourierMatrix N d)ᴴ *ᵥ
            fun kr ↦ (((rowTruncMatrix L N d)ᵀ *ᵥ (blockReversePerm L d *ᵥ y)) kr : ℂ)))) =
        ((circulantBlockToeplitz L w)ᵀ).map Complex.ofReal *ᵥ
          fun kr ↦ (((rowTruncMatrix L N d)ᵀ *ᵥ (blockReversePerm L d *ᵥ y)) kr : ℂ) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← smul_mulVec,
      ← transpose_circulantBlockToeplitz_map_ofReal_eq L w]
  rw [hv, map_ofReal_mulVec_ofReal]
  have hperm : blockReversePerm L d *ᵥ y = (blockReversePerm L d)ᵀ *ᵥ y := by
    rw [blockReversePerm_transpose]
  rw [hperm, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    ← transpose_mul, ← transpose_mul, ← transpose_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← blockHankel_eq_perm_trunc_circulant_pad hL hLN w]

/-- Concrete $N = 3, d = 2, L = 2$ non-vacuity witness: combining $1$-dimensional state and input
signals into `w : Fin 3 → Fin 2 → ℝ`, verifying the stacked Hankel identification, circulant
embedding, DFT factorization, and explicit nonzero values for both `dftHankelMulVec` and
`dftHankelTransposeMulVec`. -/
theorem dftWitness_combined_mulVec :
    let xTilde : Fin 3 → Fin 1 → ℝ := fun k _ ↦ (k.val : ℝ) + 1
    let uTilde : Fin 3 → Fin 1 → ℝ := fun k _ ↦
      if k.val = 0 then 1 else if k.val = 1 then 0 else -1
    let w : Fin 3 → Fin 2 → ℝ := combinedSignal xTilde uTilde
    let z : Fin (3 - 2 + 1) → ℝ := fun j ↦ if j.val = 0 then 2 else -1
    let y : Fin 2 × Fin 2 → ℝ := fun p ↦ (p.1.val : ℝ) + 2 * (p.2.val : ℝ) + 1
    (blockHankel 2 w).submatrix (combinedRowEquiv 2 1 1) id =
      Matrix.fromRows (blockHankel 2 xTilde) (blockHankel 2 uTilde) ∧
    (circulantBlockToeplitz 2 w).map Complex.ofReal =
      liftedFourierMatrix 3 2 * dftSymbolDiag 2 w * (fourierMatrix 3)⁻¹ ∧
    dftHankelMulVec 2 w z =
      (fun p : Fin 2 × Fin 2 ↦
        if p = (0, 0) then 0 else if p = (0, 1) then 2 else 1) ∧
    dftHankelTransposeMulVec 2 w y =
      (fun j : Fin (3 - 2 + 1) ↦ if j.val = 0 then 8 else 4) := by
  intro xTilde uTilde w z y
  have hc0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
  have hc1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
  refine ⟨submatrix_blockHankel_combinedSignal xTilde uTilde,
    circulantBlockToeplitz_map_ofReal_eq 2 w, ?_, ?_⟩
  · rw [dftHankelMulVec_eq_blockHankel_mulVec (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) w z]
    ext ⟨i, r⟩
    rw [mulVec, dotProduct, Fin.sum_univ_two]
    simp only [blockHankel_apply_of_le (by omega : 2 ≤ 3)]
    fin_cases i <;> fin_cases r
    · change w 0 (Fin.castAdd 1 (0 : Fin 1)) * z 0 + w 1 (Fin.castAdd 1 (0 : Fin 1)) * z 1 = 0
      simp only [w, combinedSignal_castAdd, xTilde, z]; norm_num
    · change w 0 (Fin.natAdd 1 (0 : Fin 1)) * z 0 + w 1 (Fin.natAdd 1 (0 : Fin 1)) * z 1 = 2
      simp only [w, combinedSignal_natAdd, uTilde, z]; norm_num
    · change w 1 (Fin.castAdd 1 (0 : Fin 1)) * z 0 + w 2 (Fin.castAdd 1 (0 : Fin 1)) * z 1 = 1
      simp only [w, combinedSignal_castAdd, xTilde, z]; norm_num
    · change w 1 (Fin.natAdd 1 (0 : Fin 1)) * z 0 + w 2 (Fin.natAdd 1 (0 : Fin 1)) * z 1 = 1
      simp only [w, combinedSignal_natAdd, uTilde, z]; norm_num
  · rw [dftHankelTransposeMulVec_eq_transpose_mulVec (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) w y]
    ext j
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [transpose_apply, blockHankel_apply_of_le (by omega : 2 ≤ 3), Fin.sum_univ_two]
    fin_cases j
    · simp only [w, hc0, hc1, combinedSignal_castAdd, combinedSignal_natAdd, xTilde, uTilde, y]
      norm_num
    · simp only [w, hc0, hc1, combinedSignal_castAdd, combinedSignal_natAdd, xTilde, uTilde, y]
      norm_num

end MatrixFreeMulVec

end Papers.arxiv_2402_13090
