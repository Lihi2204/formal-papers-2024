module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianya Li, Yongpeng Wu, Junyuan Gao, Wenjun
   Zhang, Xiang-Gen Xia, Derrick Wing Kwan Ng, Chengshan Xiao, "Asynchronous MIMO-OFDM Massive
   Unsourced Random Access with Codeword Collisions", arXiv:2405.11883 (v1),
   https://arxiv.org/abs/2405.11883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# OFDM System Model, DFT Identities, and Timing/Frequency Offset Factorization

Formalization of the asynchronous MIMO-OFDM system model in Section 2 of Tianya Li et al.,
"Asynchronous MIMO-OFDM Massive Unsourced Random Access with Codeword Collisions"
(`arXiv:2405.11883v1`), using standard Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence (`main.tex`, ll. 109–163)

* `ll. 111–115, \label{tab1}`: `OfdmSystemParams`, `table1FsfParams`, `table1FlatParams`.
* `\label{equ-1}, \label{equ-2}` (`l. 114`, `ll. 122–123`): `dftMatrix`, `partialDftMatrix`,
  `partialDftLMatrix`, `dftMatrix_mul_conjTranspose`, `dftMatrix_conjTranspose_mul`,
  `partialDftMatrix_mul_conjTranspose`, `tdReceivedSignal`, `fdDemodSignal`,
  `fdDemodSignalDiag`, `partialDftMatrix_mulVec_tdReceivedSignal`,
  `partialDftMatrix_mulVec_tdReceivedSignal_fdChannel`, `fdDemodSignal_eq_diag_of_scalar`.
* `\label{equ-4}, \label{equ-5b}`: `cyclicDelayMatrix`, `circConv`, `toDelayDiag`, `fdChannel`,
  `padChannelTaps`, `partialDftMatrix_mul_cyclicDelayMatrix_mul_conjTranspose`,
  `dftMatrix_mulVec_circConv`, `fdChannel_eq_sqrt_mul_partialDftLMatrix`.
* `\label{equ-5a}, ll. 149–153`: `cfoAccPhase`, `cfoTimeDiag`, `iciKernel`,
  `iciKernel_eq_sin_div`, `iciKernel_add_natCast`, `norm_iciKernel_lt_one`,
  `partialDftMatrix_mul_cfoTimeDiag_mul_conjTranspose`, `partialDftMatrix_cfo_to_factorization`,
  `cfoPhaseApprox_eq`.

## Formalization Notes

None (`equ-4` omits `1 / √Nc` of `F_{[s, 1:L]}`, matching `√Nc` from circular convolution;
`equ-2` ll. 122–123 coincide in the scalar-ICI regime `fdDemodSignal_eq_diag_of_scalar`).
-/

public section

namespace Papers.arxiv_2405_11883

open scoped BigOperators Matrix Real

/-! ### Section 1: OFDM System Parameters -/

/-- OFDM system parameters `(Nc, S, L)` with positivity and injective subcarrier map
`subcarriers : Fin S → Fin Nc` (zero-based indices `n_s - 1`). -/
@[ext]
structure OfdmSystemParams where
  /-- Total number of OFDM subcarriers `N_c`. -/
  Nc : ℕ
  /-- Number of occupied subcarriers `S`. -/
  S : ℕ
  /-- Cyclic prefix length `L`. -/
  L : ℕ
  /-- Positivity of total subcarrier count `N_c`. -/
  hNc : 0 < Nc
  /-- Positivity of occupied subcarrier count `S`. -/
  hS : 0 < S
  /-- Positivity of cyclic prefix length `L`. -/
  hL : 0 < L
  /-- Zero-based occupied subcarrier indices `n_s - 1 ∈ {0, ..., N_c - 1}`. -/
  subcarriers : Fin S → Fin Nc
  /-- Distinctness of occupied subcarrier indices. -/
  hInj : Function.Injective subcarriers

/-- Table 1 frequency-selective fading parameter witness: `Nc = 2048`, `S = 1024`, `L = 72`. -/
def table1FsfParams : OfdmSystemParams where
  Nc := 2048; S := 1024; L := 72
  hNc := (by decide); hS := (by decide); hL := (by decide)
  subcarriers := fun s ↦ ⟨s.val, by omega⟩
  hInj := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)

/-- Table 1 FSF parameter witness satisfies `L ≤ Nc`. -/
theorem table1FsfParams_L_le_Nc : table1FsfParams.L ≤ table1FsfParams.Nc := by decide

/-- Table 1 flat-fading parameter witness: `Nc = 2048`, `S = 128`, `L = 72`. -/
def table1FlatParams : OfdmSystemParams where
  Nc := 2048; S := 128; L := 72
  hNc := (by decide); hS := (by decide); hL := (by decide)
  subcarriers := fun s ↦ ⟨s.val, by omega⟩
  hInj := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)

/-! ### Section 2: Unitary DFT Matrix and Partial DFT Submatrices -/

/-- Normalized `Nc × Nc` unitary DFT matrix (`Matrix.unitaryDFT1D Nc`). -/
noncomputable def dftMatrix (Nc : ℕ) : Matrix (Fin Nc) (Fin Nc) ℂ :=
  Matrix.unitaryDFT1D Nc

theorem dftMatrix_def (Nc : ℕ) :
    dftMatrix Nc = Matrix.of fun n k : Fin Nc ↦ (Real.sqrt (Nc : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℕ) * (k : ℕ) / (Nc : ℂ))) := by
  ext n k; rw [dftMatrix, Matrix.unitaryDFT1D_apply, Matrix.of_apply]

@[simp, grind =]
theorem dftMatrix_apply (Nc : ℕ) (n k : Fin Nc) :
    dftMatrix Nc n k = (Real.sqrt (Nc : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℕ) * (k : ℕ) / (Nc : ℂ))) := by
  rw [dftMatrix, Matrix.unitaryDFT1D_apply]

/-- Bridge between `dftMatrix` and canonical `Matrix.unitaryDFT1D`. -/
theorem dftMatrix_eq_unitaryDFT1D (Nc : ℕ) : dftMatrix Nc = Matrix.unitaryDFT1D Nc := by rfl

/-- Partial `S × Nc` DFT matrix `F_{[s, :]}` extracting rows indexed by `p.subcarriers`. -/
noncomputable def partialDftMatrix (p : OfdmSystemParams) : Matrix (Fin p.S) (Fin p.Nc) ℂ :=
  Matrix.of fun s k ↦ dftMatrix p.Nc (p.subcarriers s) k

theorem partialDftMatrix_def (p : OfdmSystemParams) :
    partialDftMatrix p = Matrix.of fun s k ↦ dftMatrix p.Nc (p.subcarriers s) k := by rfl

@[simp, grind =]
theorem partialDftMatrix_apply (p : OfdmSystemParams) (s : Fin p.S) (k : Fin p.Nc) :
    partialDftMatrix p s k = dftMatrix p.Nc (p.subcarriers s) k := by rfl

/-- Partial `S × L` DFT submatrix `F_{[s, 1:L]}` extracting the first `L` columns. -/
noncomputable def partialDftLMatrix (p : OfdmSystemParams) (hL_le : p.L ≤ p.Nc) :
    Matrix (Fin p.S) (Fin p.L) ℂ :=
  Matrix.of fun s l ↦ dftMatrix p.Nc (p.subcarriers s) (Fin.castLE hL_le l)

theorem partialDftLMatrix_def (p : OfdmSystemParams) (hL_le : p.L ≤ p.Nc) :
    partialDftLMatrix p hL_le =
      Matrix.of fun s l ↦ dftMatrix p.Nc (p.subcarriers s) (Fin.castLE hL_le l) := by rfl

@[simp, grind =]
theorem partialDftLMatrix_apply (p : OfdmSystemParams) (hL_le : p.L ≤ p.Nc)
    (s : Fin p.S) (l : Fin p.L) :
    partialDftLMatrix p hL_le s l =
      dftMatrix p.Nc (p.subcarriers s) (Fin.castLE hL_le l) := by rfl

/-- Symmetry of the normalized DFT matrix: `(dftMatrix Nc)ᵀ = dftMatrix Nc`. -/
theorem dftMatrix_transpose (Nc : ℕ) : (dftMatrix Nc)ᵀ = dftMatrix Nc := by
  rw [dftMatrix_eq_unitaryDFT1D, Matrix.unitaryDFT1D_transpose]

/-- Right unitarity of the normalized DFT matrix: `dftMatrix Nc * (dftMatrix Nc)ᴴ = 1`. -/
theorem dftMatrix_mul_conjTranspose {Nc : ℕ} (hNc : 0 < Nc) :
    dftMatrix Nc * (dftMatrix Nc)ᴴ = 1 := by
  have : NeZero Nc := ⟨Nat.ne_of_gt hNc⟩
  rw [dftMatrix_eq_unitaryDFT1D]; exact Matrix.unitaryDFT1D_mul_conjTranspose Nc

/-- Left unitarity of the normalized DFT matrix: `(dftMatrix Nc)ᴴ * dftMatrix Nc = 1`. -/
theorem dftMatrix_conjTranspose_mul {Nc : ℕ} (hNc : 0 < Nc) :
    (dftMatrix Nc)ᴴ * dftMatrix Nc = 1 := by
  have : NeZero Nc := ⟨Nat.ne_of_gt hNc⟩
  rw [dftMatrix_eq_unitaryDFT1D]; exact Matrix.conjTranspose_mul_unitaryDFT1D Nc

/-- Semi-unitarity of the partial DFT matrix: `partialDftMatrix p * (partialDftMatrix p)ᴴ = 1`. -/
theorem partialDftMatrix_mul_conjTranspose (p : OfdmSystemParams) :
    partialDftMatrix p * (partialDftMatrix p)ᴴ = 1 := by
  ext s₁ s₂; rw [Matrix.mul_apply, Matrix.one_apply]
  have hrow : (∑ k : Fin p.Nc, partialDftMatrix p s₁ k * (partialDftMatrix p)ᴴ k s₂) =
      (dftMatrix p.Nc * (dftMatrix p.Nc)ᴴ) (p.subcarriers s₁) (p.subcarriers s₂) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.conjTranspose_apply]
  rw [hrow, dftMatrix_mul_conjTranspose p.hNc, Matrix.one_apply]; simp [p.hInj.eq_iff]

/-! ### Section 3: Cyclic Delay Shift Matrix, Circular Convolution, and Timing Offset -/

/-- Row-left cyclically shifted identity matrix `(I_{Nc})_τ`. -/
noncomputable def cyclicDelayMatrix (Nc τ : ℕ) : Matrix (Fin Nc) (Fin Nc) ℂ :=
  Matrix.of fun (i j : Fin Nc) ↦
    if (j : ℕ) % Nc = ((i : ℕ) + Nc - τ % Nc) % Nc then 1 else 0

theorem cyclicDelayMatrix_def (Nc τ : ℕ) :
    cyclicDelayMatrix Nc τ = Matrix.of fun (i j : Fin Nc) ↦
      if (j : ℕ) % Nc = ((i : ℕ) + Nc - τ % Nc) % Nc then 1 else 0 := by rfl

@[simp, grind =]
theorem cyclicDelayMatrix_apply (Nc τ : ℕ) (i j : Fin Nc) :
    cyclicDelayMatrix Nc τ i j =
      if (j : ℕ) % Nc = ((i : ℕ) + Nc - τ % Nc) % Nc then 1 else 0 := by rfl

private lemma fin_sub_val_eq_mod {Nc : ℕ} (k m : Fin Nc) :
    ((k - m : Fin Nc) : ℕ) = ((k : ℕ) + Nc - (m : ℕ)) % Nc := by
  have : NeZero Nc := ⟨Nat.ne_of_gt k.pos⟩
  rw [sub_eq_add_neg, Fin.val_add, Fin.val_neg]
  split_ifs with hm
  · subst hm; simp [Nat.mod_eq_of_lt k.isLt]
  · congr 1; have := m.isLt; omega

private lemma star_exp_neg_dft (Nc a b : ℕ) :
    starRingEnd ℂ (-(2 * Real.pi * Complex.I * (a : ℕ) * (b : ℕ) / (Nc : ℂ))) =
      2 * Real.pi * Complex.I * (a : ℕ) * (b : ℕ) / (Nc : ℂ) := by
  simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]; ring

private lemma exp_two_pi_I_mul_mod_eq (Nc : ℕ) (hNc : 0 < Nc) (a b : ℤ)
    (hab : (Nc : ℤ) ∣ a - b) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (Nc : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (Nc : ℂ)) := by
  have hNc0 : (Nc : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNc)
  obtain ⟨q, hq⟩ := hab
  have ha : (a : ℂ) = (b : ℂ) + (Nc : ℂ) * (q : ℂ) := by
    exact_mod_cast (by linarith : a = b + Nc * q)
  rw [ha, show 2 * Real.pi * Complex.I * ((b : ℂ) + (Nc : ℂ) * (q : ℂ)) / (Nc : ℂ) =
      2 * Real.pi * Complex.I * (b : ℂ) / (Nc : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) by
    field_simp [hNc0], Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cyclicDelayMatrix_mul_row (Nc τ : ℕ) (i : Fin Nc) (f : Fin Nc → ℂ) :
    (∑ j : Fin Nc, cyclicDelayMatrix Nc τ i j * f j) =
      f ⟨((i : ℕ) + Nc - τ % Nc) % Nc, Nat.mod_lt _ i.pos⟩ := by
  let j₀ : Fin Nc := ⟨((i : ℕ) + Nc - τ % Nc) % Nc, Nat.mod_lt _ i.pos⟩
  rw [Finset.sum_eq_single j₀]
  · simp [j₀, cyclicDelayMatrix_apply, Nat.mod_eq_of_lt j₀.isLt]
  · intro j _ hj
    simp [cyclicDelayMatrix_apply, Nat.mod_eq_of_lt j.isLt,
      show (j : ℕ) ≠ ((i : ℕ) + Nc - τ % Nc) % Nc from fun h ↦ hj (Fin.ext h)]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Action of `cyclicDelayMatrix Nc τ` on a vector is causal cyclic delay by `τ`. -/
theorem cyclicDelayMatrix_mulVec (Nc τ : ℕ) (x : Fin Nc → ℂ) (i : Fin Nc) :
    (cyclicDelayMatrix Nc τ *ᵥ x) i =
      x ⟨((i : ℕ) + Nc - τ % Nc) % Nc, Nat.mod_lt _ i.pos⟩ :=
  cyclicDelayMatrix_mul_row Nc τ i x

/-- `Nc`-point circular convolution `(x ⊗ h)(k) = ∑ m, x m * h ((k + Nc - m) % Nc)`. -/
def circConv (Nc : ℕ) (x h : Fin Nc → ℂ) : Fin Nc → ℂ :=
  fun k : Fin Nc ↦ ∑ m : Fin Nc, x m * h ⟨((k : ℕ) + Nc - (m : ℕ)) % Nc, Nat.mod_lt _ k.pos⟩

theorem circConv_def (Nc : ℕ) (x h : Fin Nc → ℂ) :
    circConv Nc x h = fun k : Fin Nc ↦
      ∑ m : Fin Nc, x m * h ⟨((k : ℕ) + Nc - (m : ℕ)) % Nc, Nat.mod_lt _ k.pos⟩ := by rfl

@[simp, grind =]
theorem circConv_apply (Nc : ℕ) (x h : Fin Nc → ℂ) (k : Fin Nc) :
    circConv Nc x h k =
      ∑ m : Fin Nc, x m * h ⟨((k : ℕ) + Nc - (m : ℕ)) % Nc, Nat.mod_lt _ k.pos⟩ := by rfl

private lemma circConv_apply_sub (Nc : ℕ) (x h : Fin Nc → ℂ) (k : Fin Nc) :
    circConv Nc x h k = ∑ m : Fin Nc, x m * h (k - m) := by
  rw [circConv_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by congr 2; exact Fin.ext (fin_sub_val_eq_mod k m).symm

/-- Circular convolution coincides with multiplication by `Matrix.circulant h`. -/
theorem circConv_eq_circulant_mulVec (Nc : ℕ) (x h : Fin Nc → ℂ) :
    circConv Nc x h = Matrix.circulant h *ᵥ x := by
  ext k; rw [circConv_apply_sub, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.circulant_apply, mul_comm]

/-- Frequency-domain timing-offset diagonal matrix `P_{τ}` with `s`-th diagonal entry
`exp(-2πi · subcarriers s · τ / Nc)`. -/
noncomputable def toDelayDiag (p : OfdmSystemParams) (τ : ℕ) : Matrix (Fin p.S) (Fin p.S) ℂ :=
  Matrix.diagonal fun s ↦
    Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * τ / (p.Nc : ℂ))

theorem toDelayDiag_def (p : OfdmSystemParams) (τ : ℕ) :
    toDelayDiag p τ = Matrix.diagonal fun s ↦
      Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * τ / (p.Nc : ℂ)) := by rfl

@[simp, grind =]
theorem toDelayDiag_apply (p : OfdmSystemParams) (τ : ℕ) (s₁ s₂ : Fin p.S) :
    toDelayDiag p τ s₁ s₂ = if s₁ = s₂ then
      Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s₁ : ℕ) * τ / (p.Nc : ℂ))
      else 0 := by simp only [toDelayDiag, Matrix.diagonal_apply]

/-- Right eigenvector intertwining of cyclic delay with `(partialDftMatrix p)ᴴ`. -/
theorem cyclicDelayMatrix_mul_conjTranspose_partialDftMatrix (p : OfdmSystemParams)
    (τ : ℕ) :
    cyclicDelayMatrix p.Nc τ * (partialDftMatrix p)ᴴ =
      (partialDftMatrix p)ᴴ * toDelayDiag p τ := by
  ext i s
  let j₀ : Fin p.Nc := ⟨((i : ℕ) + p.Nc - τ % p.Nc) % p.Nc, Nat.mod_lt _ i.pos⟩
  rw [Matrix.mul_apply, cyclicDelayMatrix_mul_row p.Nc τ i (fun j ↦ (partialDftMatrix p)ᴴ j s),
    toDelayDiag, Matrix.mul_diagonal]
  simp only [Matrix.conjTranspose_apply, partialDftMatrix_apply, dftMatrix_apply,
    RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  rw [star_exp_neg_dft, star_exp_neg_dft, mul_assoc ((Real.sqrt (p.Nc : ℝ) : ℂ)⁻¹),
    ← Complex.exp_add]
  congr 1
  rw [show 2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * (j₀ : ℕ) / (p.Nc : ℂ) =
      2 * Real.pi * Complex.I * (((p.subcarriers s : ℤ) * (j₀ : ℤ) : ℤ) : ℂ) / (p.Nc : ℂ) by
    push_cast; ring,
    show 2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * (i : ℕ) / (p.Nc : ℂ) +
      -2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * (τ : ℕ) / (p.Nc : ℂ) =
      2 * Real.pi * Complex.I *
        (((p.subcarriers s : ℤ) * ((i : ℤ) - (τ : ℤ)) : ℤ) : ℂ) / (p.Nc : ℂ) by
    push_cast; ring]
  refine exp_two_pi_I_mul_mod_eq p.Nc p.hNc _ _ ?_
  have hτ_le : τ % p.Nc ≤ (i : ℕ) + p.Nc := (Nat.mod_lt τ p.hNc).le.trans (Nat.le_add_left _ _)
  have hz1 : (i : ℤ) + (p.Nc : ℤ) - ((τ % p.Nc : ℕ) : ℤ) =
      (j₀ : ℤ) + ((((i : ℕ) + p.Nc - τ % p.Nc) / p.Nc : ℕ) : ℤ) * (p.Nc : ℤ) := by
    exact_mod_cast (by simpa [j₀, Nat.mul_comm] using
      (Nat.mod_add_div ((i : ℕ) + p.Nc - τ % p.Nc) p.Nc).symm :
      (i : ℕ) + p.Nc - τ % p.Nc = (j₀ : ℕ) + ((i : ℕ) + p.Nc - τ % p.Nc) / p.Nc * p.Nc)
  have hz2 : (τ : ℤ) = ((τ % p.Nc : ℕ) : ℤ) + ((τ / p.Nc : ℕ) : ℤ) * (p.Nc : ℤ) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.mod_add_div τ p.Nc).symm :
      τ = τ % p.Nc + τ / p.Nc * p.Nc)
  have hdiff : (j₀ : ℤ) - ((i : ℤ) - (τ : ℤ)) =
      (((τ / p.Nc : ℕ) : ℤ) + 1 - ((((i : ℕ) + p.Nc - τ % p.Nc) / p.Nc : ℕ) : ℤ)) *
        (p.Nc : ℤ) := by linarith
  refine ⟨(p.subcarriers s : ℤ) *
      (((τ / p.Nc : ℕ) : ℤ) + 1 - ((((i : ℕ) + p.Nc - τ % p.Nc) / p.Nc : ℕ) : ℤ)), ?_⟩
  linear_combination (p.subcarriers s : ℤ) * hdiff

/-- Timing-offset phase rotation matrix factorization (`equ-5b`):
`partialDftMatrix p * cyclicDelayMatrix p.Nc τ * (partialDftMatrix p)ᴴ = toDelayDiag p τ`. -/
theorem partialDftMatrix_mul_cyclicDelayMatrix_mul_conjTranspose (p : OfdmSystemParams) (τ : ℕ) :
    partialDftMatrix p * cyclicDelayMatrix p.Nc τ * (partialDftMatrix p)ᴴ = toDelayDiag p τ := by
  rw [Matrix.mul_assoc, cyclicDelayMatrix_mul_conjTranspose_partialDftMatrix,
    ← Matrix.mul_assoc, partialDftMatrix_mul_conjTranspose, Matrix.one_mul]

/-- Circular convolution theorem for `dftMatrix` (`√Nc • ((F *ᵥ x) * (F *ᵥ h))`). -/
theorem dftMatrix_mulVec_circConv (Nc : ℕ) (x h : Fin Nc → ℂ) :
    dftMatrix Nc *ᵥ circConv Nc x h =
      Real.sqrt (Nc : ℝ) • ((dftMatrix Nc *ᵥ x) * (dftMatrix Nc *ᵥ h)) := by
  rcases Nat.eq_zero_or_pos Nc with rfl | hNc
  · ext r; exact r.elim0
  have : NeZero Nc := ⟨Nat.ne_of_gt hNc⟩
  have hsqrt0 : (Real.sqrt (Nc : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hNc))
  ext r; rw [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, Pi.mul_apply,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have hstep1 : (∑ k : Fin Nc, dftMatrix Nc r k * circConv Nc x h k) =
      ∑ m : Fin Nc, x m * ∑ d : Fin Nc, dftMatrix Nc r (d + m) * h d := by
    simp_rw [circConv_apply_sub, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.addRight m)]
    exact Finset.sum_congr rfl fun d _ ↦ by
      change dftMatrix Nc r (d + m) * (x m * h (d + m - m)) = x m * (dftMatrix Nc r (d + m) * h d)
      rw [add_sub_cancel_right]; ring
  have hexp_add (d m : Fin Nc) : dftMatrix Nc r (d + m) =
      (Real.sqrt (Nc : ℝ) : ℂ) * dftMatrix Nc r d * dftMatrix Nc r m := by
    simp only [dftMatrix_apply]
    have hdiv : ((d + m : Fin Nc) : ℕ) + ((d : ℕ) + (m : ℕ)) / Nc * Nc = (d : ℕ) + (m : ℕ) := by
      rw [Fin.val_add, Nat.mul_comm]; exact Nat.mod_add_div ((d : ℕ) + (m : ℕ)) Nc
    have hmod_eq : Complex.exp (-(2 * Real.pi * Complex.I * (r : ℕ) *
          ((d + m : Fin Nc) : ℕ) / (Nc : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (r : ℕ) * (d : ℕ) / (Nc : ℂ))) *
        Complex.exp (-(2 * Real.pi * Complex.I * (r : ℕ) * (m : ℕ) / (Nc : ℂ))) := by
      rw [← Complex.exp_add, show -(2 * Real.pi * Complex.I * (r : ℕ) * ((d + m : Fin Nc) : ℕ) /
          (Nc : ℂ)) = 2 * Real.pi * Complex.I * ((-((r : ℤ) * ((d + m : Fin Nc) : ℤ)) : ℤ) : ℂ) /
          (Nc : ℂ) by push_cast; ring,
        show -(2 * Real.pi * Complex.I * (r : ℕ) * (d : ℕ) / (Nc : ℂ)) +
          -(2 * Real.pi * Complex.I * (r : ℕ) * (m : ℕ) / (Nc : ℂ)) =
          2 * Real.pi * Complex.I * ((-((r : ℤ) * ((d : ℤ) + (m : ℤ))) : ℤ) : ℂ) / (Nc : ℂ) by
        push_cast; ring]
      refine exp_two_pi_I_mul_mod_eq Nc hNc _ _ ⟨(r : ℤ) * (((d : ℕ) + (m : ℕ)) / Nc : ℕ), ?_⟩
      have hz : ((d + m : Fin Nc) : ℤ) + ((((d : ℕ) + (m : ℕ)) / Nc : ℕ) : ℤ) * (Nc : ℤ) =
          (d : ℤ) + (m : ℤ) := by exact_mod_cast hdiv
      linarith [congrArg ((r : ℤ) * ·) hz]
    rw [hmod_eq]; field_simp [hsqrt0]
  rw [hstep1]; simp_rw [hexp_add]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

/-! ### Section 4: CFO Diagonal Matrix, ICI Dirichlet Kernel, and Signal Equations -/

/-- Accumulated CFO phase factor `φ_k^t = exp(2πi · ε · (L + (t - 1)(L + Nc)) / Nc)`. -/
noncomputable def cfoAccPhase (Nc L t : ℕ) (ε : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ε * ((L : ℝ) + ((t : ℝ) - 1) * (L + Nc)) / Nc)

theorem cfoAccPhase_def (Nc L t : ℕ) (ε : ℝ) :
    cfoAccPhase Nc L t ε = Complex.exp
      (2 * Real.pi * Complex.I * ε * ((L : ℝ) + ((t : ℝ) - 1) * (L + Nc)) / Nc) := by rfl

/-- Time-domain CFO phase diagonal matrix `D_{ε}^t = φ^t · diag(n ↦ exp(2πi · ε · n / Nc))`. -/
noncomputable def cfoTimeDiag (Nc L t : ℕ) (ε : ℝ) : Matrix (Fin Nc) (Fin Nc) ℂ :=
  cfoAccPhase Nc L t ε •
    Matrix.diagonal (fun n : Fin Nc ↦ Complex.exp (2 * Real.pi * Complex.I * ε * n / Nc))

theorem cfoTimeDiag_def (Nc L t : ℕ) (ε : ℝ) :
    cfoTimeDiag Nc L t ε = cfoAccPhase Nc L t ε • Matrix.diagonal
      (fun n : Fin Nc ↦ Complex.exp (2 * Real.pi * Complex.I * ε * n / Nc)) := by rfl

@[simp, grind =]
theorem cfoTimeDiag_apply (Nc L t : ℕ) (ε : ℝ) (n₁ n₂ : Fin Nc) :
    cfoTimeDiag Nc L t ε n₁ n₂ = if n₁ = n₂ then
      cfoAccPhase Nc L t ε * Complex.exp (2 * Real.pi * Complex.I * ε * n₁ / Nc) else 0 := by
  rw [cfoTimeDiag, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with h <;> simp [h]

/-- Inter-carrier interference (ICI) Dirichlet kernel
`P(x) = (1 / Nc) ∑_{n=0}^{Nc-1} exp(2πi · x · n / Nc)`. -/
noncomputable def iciKernel (Nc : ℕ) (x : ℝ) : ℂ :=
  (1 / (Nc : ℂ)) * ∑ n : Fin Nc, Complex.exp (2 * Real.pi * Complex.I * x * n / Nc)

theorem iciKernel_def (Nc : ℕ) (x : ℝ) :
    iciKernel Nc x = (1 / (Nc : ℂ)) *
      ∑ n : Fin Nc, Complex.exp (2 * Real.pi * Complex.I * x * n / Nc) := by rfl

/-- At `x = 0`, the ICI kernel evaluates to `1` when `0 < Nc`. -/
@[simp]
theorem iciKernel_zero {Nc : ℕ} (hNc : 0 < Nc) : iciKernel Nc 0 = 1 := by
  simp [iciKernel, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNc)]

/-- Periodicity of `iciKernel` under `Nc`-shifts: `iciKernel Nc (x + Nc) = iciKernel Nc x`. -/
theorem iciKernel_add_natCast (Nc : ℕ) (x : ℝ) : iciKernel Nc (x + Nc) = iciKernel Nc x := by
  rcases Nat.eq_zero_or_pos Nc with rfl | hNc
  · simp [iciKernel]
  have hNc0 : (Nc : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNc)
  rw [iciKernel, iciKernel]; congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show 2 * Real.pi * Complex.I * ((x + Nc : ℝ) : ℂ) * (n : ℂ) / (Nc : ℂ) =
      2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ) / (Nc : ℂ) +
        ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNc0],
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cfo_exp_ne_one {Nc : ℕ} (hNc : 0 < Nc) {x : ℝ} (hx : ∀ k : ℤ, x ≠ k * Nc) :
    Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (Nc : ℂ)) ≠ 1 := by
  intro hexp; rw [Complex.exp_eq_one_iff] at hexp; obtain ⟨k, hk⟩ := hexp
  have hNc0 : (Nc : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNc)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hxk : (x : ℂ) / (Nc : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hk)
  have hxc : (x : ℂ) = ((k * Nc : ℤ) : ℂ) := by
    calc (x : ℂ) = ((x : ℂ) / (Nc : ℂ)) * (Nc : ℂ) := (div_mul_cancel₀ _ hNc0).symm
      _ = ((k * Nc : ℤ) : ℂ) := by rw [hxk]; push_cast; ring
  exact hx k (by exact_mod_cast hxc)

/-- Closed-form Dirichlet sine-ratio formula for `iciKernel` (`main.tex:149`). -/
theorem iciKernel_eq_sin_div {Nc : ℕ} (hNc : 0 < Nc) {x : ℝ} (hx : ∀ k : ℤ, x ≠ k * Nc) :
    iciKernel Nc x =
      ((Real.sin (Real.pi * x) / (Nc * Real.sin (Real.pi * x / Nc)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * Real.pi * x * (Nc - 1) / Nc) := by
  have hNcR : (Nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNc)
  have hNcC : (Nc : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNc)
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (Nc : ℂ))
  have hz_ne : z ≠ 1 := cfo_exp_ne_one hNc hx
  have hpow (n : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * n / (Nc : ℂ)) = z ^ n := by
    simp only [z, ← Complex.exp_nat_mul]; congr 1; ring
  have hsum : (∑ n : Fin Nc, Complex.exp (2 * Real.pi * Complex.I * x * n / Nc)) =
      (z ^ Nc - 1) / (z - 1) := by
    rw [← geom_sum_eq hz_ne, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun n _ ↦ hpow n.val
  have hsin_ne : Real.sin (Real.pi * x / Nc) ≠ 0 := by
    intro hsin; rw [Real.sin_eq_zero_iff] at hsin; obtain ⟨k, hk⟩ := hsin
    have h2 : x / (Nc : ℝ) = k := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hk.symm)
    exact hx k (by rw [← div_mul_cancel₀ x hNcR, h2])
  have hexp_sub_sin (θ : ℂ) : Complex.exp (2 * θ * Complex.I) - 1 =
      Complex.exp (θ * Complex.I) * (2 * Complex.I * Complex.sin θ) := by
    rw [Complex.sin]
    have h1 : Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    have h2 : Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) =
        Complex.exp (2 * θ * Complex.I) := by rw [← Complex.exp_add]; congr 1; ring
    linear_combination -h2 + h1 - Complex.exp (θ * Complex.I) *
      (Complex.exp (-θ * Complex.I) - Complex.exp (θ * Complex.I)) * Complex.I_mul_I
  have hzN : z ^ Nc = Complex.exp (2 * (Real.pi * (x : ℂ)) * Complex.I) := by
    rw [← hpow Nc]; congr 1; field_simp [hNcC]
  have hz1 : z = Complex.exp (2 * (Real.pi * (x : ℂ) / (Nc : ℂ)) * Complex.I) := by
    simp only [z]; congr 1; ring
  have hsin1 : Complex.sin (Real.pi * (x : ℂ)) = (Real.sin (Real.pi * x) : ℂ) := by
    simp only [← Complex.ofReal_mul, Complex.ofReal_sin]
  have hsin2 : Complex.sin (Real.pi * (x : ℂ) / (Nc : ℂ)) =
      (Real.sin (Real.pi * x / Nc) : ℂ) := by
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_sin]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsinC : (Real.sin (Real.pi * x / Nc) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  rw [iciKernel, hsum, hzN, hz1, hexp_sub_sin (Real.pi * (x : ℂ)),
    hexp_sub_sin (Real.pi * (x : ℂ) / (Nc : ℂ)), hsin1, hsin2,
    show (Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
          (2 * Complex.I * (Real.sin (Real.pi * x) : ℂ))) /
        (Complex.exp (Real.pi * (x : ℂ) / (Nc : ℂ) * Complex.I) *
          (2 * Complex.I * (Real.sin (Real.pi * x / Nc) : ℂ))) =
        ((Real.sin (Real.pi * x) : ℂ) / (Real.sin (Real.pi * x / Nc) : ℂ)) *
          (Complex.exp (Real.pi * (x : ℂ) * Complex.I) /
            Complex.exp (Real.pi * (x : ℂ) / (Nc : ℂ) * Complex.I)) by
      field_simp [h2I, hsinC, Complex.exp_ne_zero], ← Complex.exp_sub,
    show Real.pi * (x : ℂ) * Complex.I - Real.pi * (x : ℂ) / (Nc : ℂ) * Complex.I =
      Complex.I * Real.pi * x * (Nc - 1) / Nc by field_simp [hNcC]]
  push_cast; field_simp [hNcC, hsinC]

/-- Strict ICI attenuation (`main.tex:151`): for `2 ≤ Nc` and `∀ k : ℤ, ε ≠ k * Nc`,
`‖iciKernel Nc ε‖ < 1`. -/
theorem norm_iciKernel_lt_one {Nc : ℕ} (hNc : 2 ≤ Nc) {ε : ℝ} (hε : ∀ k : ℤ, ε ≠ k * Nc) :
    ‖iciKernel Nc ε‖ < 1 := by
  have hNc_pos : 0 < Nc := by omega
  have hNcR : (0 : ℝ) < (Nc : ℝ) := Nat.cast_pos.mpr hNc_pos
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) / (Nc : ℂ))
  have hz_ne : z ≠ 1 := cfo_exp_ne_one hNc_pos hε
  have hz_norm : ‖z‖ = 1 := by
    simp only [z, show 2 * Real.pi * Complex.I * (ε : ℂ) / (Nc : ℂ) =
      ((2 * Real.pi * ε / (Nc : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz_nsq : z.re * z.re + z.im * z.im = 1 := by
    have hsq := congrArg (· ^ 2) hz_norm
    rwa [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply,
      one_pow] at hsq
  have hz_re_lt : z.re < 1 := by
    refine lt_of_le_of_ne ((le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hz_norm.le))
      fun hre ↦ hz_ne (Complex.ext hre ?_)
    rw [hre] at hz_nsq; simp only [Complex.one_im]; nlinarith
  have hpair_lt : ‖1 + z‖ < 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), Complex.norm_def,
      Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith
  let i0 : Fin Nc := ⟨0, by omega⟩; let i1 : Fin Nc := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let S2 : Finset (Fin Nc) := {i0, i1}
  have h01 : ∑ n ∈ S2, z ^ (n : ℕ) = 1 + z := by simp [S2, hi01, i0, i1]
  have hcard : (Finset.univ \ S2).card = Nc - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
    simp [S2, Finset.card_pair hi01]
  have hnorm_sum :
      ‖∑ n : Fin Nc, Complex.exp (2 * Real.pi * Complex.I * ε * n / Nc)‖ < (Nc : ℝ) := by
    rw [show (∑ n : Fin Nc, Complex.exp (2 * Real.pi * Complex.I * ε * n / Nc)) =
        ∑ n : Fin Nc, z ^ (n : ℕ) from Finset.sum_congr rfl fun (n : Fin Nc) _ ↦ by
      simp only [z, ← Complex.exp_nat_mul]; congr 1; ring,
      ← Finset.sum_sdiff (Finset.subset_univ S2), add_comm, h01]
    have htri := (norm_add_le (1 + z) _).trans
      (add_le_add le_rfl (norm_sum_le (Finset.univ \ S2) fun n : Fin Nc ↦ z ^ (n : ℕ)))
    have hrest : ∑ n ∈ Finset.univ \ S2, ‖z ^ (n : ℕ)‖ = ((Nc - 2 : ℕ) : ℝ) := by
      simp [hz_norm, hcard]
    linarith [show (2 : ℝ) + ((Nc - 2 : ℕ) : ℝ) = Nc from by
      exact_mod_cast (by omega : 2 + (Nc - 2) = Nc)]
  rw [iciKernel, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (Nc : ℝ)) * ‖∑ n : Fin Nc, Complex.exp (2 * Real.pi * Complex.I * ε * n / Nc)‖
      < (1 / (Nc : ℝ)) * (Nc : ℝ) := mul_lt_mul_of_pos_left hnorm_sum (one_div_pos.mpr hNcR)
    _ = 1 := one_div_mul_cancel hNcR.ne'

/-- Frequency-domain CFO interference matrix factorization (`equ-5a`). -/
theorem partialDftMatrix_mul_cfoTimeDiag_mul_conjTranspose (p : OfdmSystemParams) (t : ℕ)
    (ε : ℝ) :
    partialDftMatrix p * cfoTimeDiag p.Nc p.L t ε * (partialDftMatrix p)ᴴ =
      cfoAccPhase p.Nc p.L t ε • Matrix.of (fun s₁ s₂ ↦
        iciKernel p.Nc ((p.subcarriers s₂ : ℝ) - (p.subcarriers s₁ : ℝ) + ε)) := by
  have hsqrt_sq : (Real.sqrt (p.Nc : ℝ) : ℂ)⁻¹ * (Real.sqrt (p.Nc : ℝ) : ℂ)⁻¹ =
      1 / (p.Nc : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p.Nc),
      Complex.ofReal_natCast, one_div]
  ext s₁ s₂; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, iciKernel]
  have hterm (n : Fin p.Nc) :
      (partialDftMatrix p * cfoTimeDiag p.Nc p.L t ε) s₁ n * (partialDftMatrix p)ᴴ n s₂ =
        cfoAccPhase p.Nc p.L t ε * (1 / (p.Nc : ℂ)) * Complex.exp (2 * Real.pi * Complex.I *
          (((p.subcarriers s₂ : ℝ) - (p.subcarriers s₁ : ℝ) + ε : ℝ) : ℂ) * n / p.Nc) := by
    rw [Matrix.mul_apply]
    have hdiag : (∑ m : Fin p.Nc, partialDftMatrix p s₁ m * cfoTimeDiag p.Nc p.L t ε m n) =
        partialDftMatrix p s₁ n *
          (cfoAccPhase p.Nc p.L t ε * Complex.exp (2 * Real.pi * Complex.I * ε * n / p.Nc)) := by
      rw [Finset.sum_eq_single n] <;> simp_all [cfoTimeDiag_apply]
    rw [hdiag, Matrix.conjTranspose_apply, partialDftMatrix_apply, partialDftMatrix_apply,
      dftMatrix_apply, dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
      ← Complex.exp_conj, star_exp_neg_dft]
    calc _ = (Real.sqrt (p.Nc : ℝ) : ℂ)⁻¹ * (Real.sqrt (p.Nc : ℝ) : ℂ)⁻¹ *
          (cfoAccPhase p.Nc p.L t ε * (Complex.exp (-(2 * Real.pi * Complex.I *
            (p.subcarriers s₁ : ℕ) * (n : ℕ) / (p.Nc : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ε * n / p.Nc) *
          Complex.exp (2 * Real.pi * Complex.I * (p.subcarriers s₂ : ℕ) * (n : ℕ) /
            (p.Nc : ℂ)))) := by ring
      _ = _ := by
        rw [hsqrt_sq, ← Complex.exp_add, ← Complex.exp_add, mul_left_comm (1 / (p.Nc : ℂ)),
          ← mul_assoc]
        congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, mul_assoc]

/-- Diagonal entries of the CFO frequency-domain matrix equal `cfoAccPhase * iciKernel`. -/
theorem partialDftMatrix_mul_cfoTimeDiag_mul_conjTranspose_diag (p : OfdmSystemParams) (t : ℕ)
    (ε : ℝ) (s : Fin p.S) :
    (partialDftMatrix p * cfoTimeDiag p.Nc p.L t ε * (partialDftMatrix p)ᴴ) s s =
      cfoAccPhase p.Nc p.L t ε * iciKernel p.Nc ε := by
  rw [partialDftMatrix_mul_cfoTimeDiag_mul_conjTranspose, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, sub_self, zero_add]

/-- Joint CFO-TO frequency-domain matrix factorization (`equ-2`). -/
theorem partialDftMatrix_cfo_to_factorization (p : OfdmSystemParams) (t : ℕ) (ε : ℝ) (τ : ℕ) :
    partialDftMatrix p * (cfoTimeDiag p.Nc p.L t ε * cyclicDelayMatrix p.Nc τ) *
        (partialDftMatrix p)ᴴ =
      (partialDftMatrix p * cfoTimeDiag p.Nc p.L t ε * (partialDftMatrix p)ᴴ) *
        toDelayDiag p τ := by
  rw [← Matrix.mul_assoc (partialDftMatrix p), Matrix.mul_assoc _ (cyclicDelayMatrix p.Nc τ),
    cyclicDelayMatrix_mul_conjTranspose_partialDftMatrix, ← Matrix.mul_assoc]

/-- Accumulated CFO phase approximation identity (`equ-6`, `main.tex:153`). -/
theorem cfoPhaseApprox_eq (Nc L t : ℕ) (ε : ℝ) :
    cfoAccPhase Nc L t ε * Complex.exp (Complex.I * Real.pi * ε * (Nc - 1) / Nc) =
      Complex.exp (2 * Real.pi * Complex.I * ε *
        (((L + Nc : ℝ) * t - ((Nc : ℝ) + 1) / 2)) / Nc) := by
  rw [cfoAccPhase, ← Complex.exp_add]; congr 1
  rcases Nat.eq_zero_or_pos Nc with rfl | hNc
  · simp
  have hNcC : (Nc : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNc)
  push_cast; field_simp [hNcC]; ring

/-! ### Section 5: Time-Domain and Frequency-Domain Signal Equations -/

/-- Frequency-domain multipath channel (`equ-4`, `main.tex:128`). -/
noncomputable def fdChannel (p : OfdmSystemParams) {Lk : ℕ} (α : Fin Lk → ℂ)
    (τl : Fin Lk → ℕ) : Fin p.S → ℂ :=
  fun s ↦ ∑ l : Fin Lk, α l *
    Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * (τl l : ℕ) / (p.Nc : ℂ))

theorem fdChannel_def (p : OfdmSystemParams) {Lk : ℕ} (α : Fin Lk → ℂ) (τl : Fin Lk → ℕ) :
    fdChannel p α τl = fun s ↦ ∑ l : Fin Lk, α l * Complex.exp
      (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * (τl l : ℕ) / (p.Nc : ℂ)) := by rfl

@[simp, grind =]
theorem fdChannel_apply (p : OfdmSystemParams) {Lk : ℕ} (α : Fin Lk → ℂ) (τl : Fin Lk → ℕ)
    (s : Fin p.S) :
    fdChannel p α τl s = ∑ l : Fin Lk, α l * Complex.exp
      (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) * (τl l : ℕ) / (p.Nc : ℂ)) := by rfl

/-- Time-domain channel impulse response padded from `Fin p.L` to `Fin p.Nc`. -/
def padChannelTaps (p : OfdmSystemParams) (hTd : Fin p.L → ℂ) : Fin p.Nc → ℂ :=
  fun (n : Fin p.Nc) ↦ if h : (n : ℕ) < p.L then hTd ⟨n, h⟩ else 0

theorem padChannelTaps_def (p : OfdmSystemParams) (hTd : Fin p.L → ℂ) :
    padChannelTaps p hTd =
      fun (n : Fin p.Nc) ↦ if h : (n : ℕ) < p.L then hTd ⟨n, h⟩ else 0 := by rfl

@[simp, grind =]
theorem padChannelTaps_apply (p : OfdmSystemParams) (hTd : Fin p.L → ℂ) (n : Fin p.Nc) :
    padChannelTaps p hTd n = if h : (n : ℕ) < p.L then hTd ⟨n, h⟩ else 0 := by rfl

/-- Partial DFT of a CP-length padded channel vector equals `partialDftLMatrix p hL_le *ᵥ hTd`. -/
theorem partialDftMatrix_mulVec_padChannelTaps (p : OfdmSystemParams) (hL_le : p.L ≤ p.Nc)
    (hTd : Fin p.L → ℂ) :
    partialDftMatrix p *ᵥ padChannelTaps p hTd = partialDftLMatrix p hL_le *ᵥ hTd := by
  ext s; rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  have hpad (n : Fin p.Nc) : padChannelTaps p hTd n =
      ∑ l : Fin p.L, if n = Fin.castLE hL_le l then hTd l else 0 := by
    rw [padChannelTaps_apply]; split_ifs with hn
    · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin p.L)]
      · simp
      · intro l _ hl
        simp [show n ≠ Fin.castLE hL_le l from fun h ↦ hl (Fin.ext (congrArg Fin.val h).symm)]
      · simp
    · refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
      simp [show n ≠ Fin.castLE hL_le l from fun h ↦ hn (by rw [h]; exact l.isLt)]
  simp_rw [hpad, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single (Fin.castLE hL_le l)] <;> simp_all

/-- Unnormalized `F_{[s, 1:L]}` channel response cancels `1 / √Nc` against `√Nc`, yielding
`fdChannel` when taps lie strictly within `[0, L)`. -/
theorem fdChannel_eq_sqrt_mul_partialDftLMatrix (p : OfdmSystemParams) (hL_le : p.L ≤ p.Nc)
    {Lk : ℕ} (α : Fin Lk → ℂ) (τl : Fin Lk → ℕ) (hτ_lt : ∀ l : Fin Lk, τl l < p.L) :
    fdChannel p α τl = Real.sqrt (p.Nc : ℝ) •
      (partialDftLMatrix p hL_le *ᵥ
        (fun i : Fin p.L ↦ ∑ l : Fin Lk, if (i : ℕ) = τl l then α l else 0)) := by
  have hsqrt0 : (Real.sqrt (p.Nc : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr p.hNc))
  ext s; rw [fdChannel_apply, Pi.smul_apply, Complex.real_smul, Matrix.mulVec, dotProduct]
  have hterm (i : Fin p.L) :
      partialDftLMatrix p hL_le s i * (∑ l : Fin Lk, if (i : ℕ) = τl l then α l else 0) =
      (Real.sqrt (p.Nc : ℝ) : ℂ)⁻¹ *
        ∑ l : Fin Lk, if (i : ℕ) = τl l then
          α l * Complex.exp (-2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) *
            (τl l : ℕ) / (p.Nc : ℂ)) else 0 := by
    rw [partialDftLMatrix_apply, dftMatrix_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hil
    · rw [Fin.val_castLE, hil, show -(2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) *
        (τl l : ℕ) / (p.Nc : ℂ)) = -2 * Real.pi * Complex.I * (p.subcarriers s : ℕ) *
          (τl l : ℕ) / (p.Nc : ℂ) by ring]; ring
    · simp
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt0, one_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  symm; rw [Finset.sum_eq_single (⟨τl l, hτ_lt l⟩ : Fin p.L)]
  · simp
  · intro i _ hi; simp [show (i : ℕ) ≠ τl l from fun h ↦ hi (Fin.ext h)]
  · simp

/-- Time-domain received signal at one antenna on symbol `t` (`equ-1`, `main.tex:116`). -/
noncomputable def tdReceivedSignal (p : OfdmSystemParams) {Ka : ℕ}
    (ε : Fin Ka → ℝ) (τ : Fin Ka → ℕ) (t : ℕ)
    (x : Fin Ka → Fin p.S → ℂ) (hTd : Fin Ka → Fin p.Nc → ℂ)
    (z : Fin p.Nc → ℂ) : Fin p.Nc → ℂ :=
  (∑ k : Fin Ka, circConv p.Nc ((cfoTimeDiag p.Nc p.L t (ε k) * cyclicDelayMatrix p.Nc (τ k)) *ᵥ
      ((partialDftMatrix p)ᴴ *ᵥ x k)) (hTd k)) + z

theorem tdReceivedSignal_def (p : OfdmSystemParams) {Ka : ℕ}
    (ε : Fin Ka → ℝ) (τ : Fin Ka → ℕ) (t : ℕ)
    (x : Fin Ka → Fin p.S → ℂ) (hTd : Fin Ka → Fin p.Nc → ℂ) (z : Fin p.Nc → ℂ) :
    tdReceivedSignal p ε τ t x hTd z = (∑ k : Fin Ka, circConv p.Nc
      ((cfoTimeDiag p.Nc p.L t (ε k) * cyclicDelayMatrix p.Nc (τ k)) *ᵥ
        ((partialDftMatrix p)ᴴ *ᵥ x k)) (hTd k)) + z := by rfl

@[simp, grind =]
theorem tdReceivedSignal_apply (p : OfdmSystemParams) {Ka : ℕ}
    (ε : Fin Ka → ℝ) (τ : Fin Ka → ℕ) (t : ℕ)
    (x : Fin Ka → Fin p.S → ℂ) (hTd : Fin Ka → Fin p.Nc → ℂ)
    (z : Fin p.Nc → ℂ) (n : Fin p.Nc) :
    tdReceivedSignal p ε τ t x hTd z n = (∑ k : Fin Ka, circConv p.Nc
      ((cfoTimeDiag p.Nc p.L t (ε k) * cyclicDelayMatrix p.Nc (τ k)) *ᵥ
        ((partialDftMatrix p)ᴴ *ᵥ x k)) (hTd k) n) + z n := by simp [tdReceivedSignal]

/-- Frequency-domain demodulated signal in Hadamard-product form (`equ-2`, `main.tex:122`). -/
noncomputable def fdDemodSignal (p : OfdmSystemParams) {Ka : ℕ}
    (Pε : Fin Ka → Matrix (Fin p.S) (Fin p.S) ℂ) (τ : Fin Ka → ℕ)
    (x h : Fin Ka → Fin p.S → ℂ) (z : Fin p.S → ℂ) : Fin p.S → ℂ :=
  (∑ k : Fin Ka, (Pε k *ᵥ (toDelayDiag p (τ k) *ᵥ x k)) * h k) + z

theorem fdDemodSignal_def (p : OfdmSystemParams) {Ka : ℕ}
    (Pε : Fin Ka → Matrix (Fin p.S) (Fin p.S) ℂ) (τ : Fin Ka → ℕ)
    (x h : Fin Ka → Fin p.S → ℂ) (z : Fin p.S → ℂ) :
    fdDemodSignal p Pε τ x h z =
      (∑ k : Fin Ka, (Pε k *ᵥ (toDelayDiag p (τ k) *ᵥ x k)) * h k) + z := by rfl

@[simp, grind =]
theorem fdDemodSignal_apply (p : OfdmSystemParams) {Ka : ℕ}
    (Pε : Fin Ka → Matrix (Fin p.S) (Fin p.S) ℂ) (τ : Fin Ka → ℕ)
    (x h : Fin Ka → Fin p.S → ℂ) (z : Fin p.S → ℂ) (s : Fin p.S) :
    fdDemodSignal p Pε τ x h z s =
      (∑ k : Fin Ka, (Pε k *ᵥ (toDelayDiag p (τ k) *ᵥ x k)) s * h k s) + z s := by
  simp [fdDemodSignal]

/-- FD demodulated signal in diagonal-symbol matrix form (`equ-2`, `main.tex:123`). -/
noncomputable def fdDemodSignalDiag (p : OfdmSystemParams) {Ka : ℕ}
    (Pε : Fin Ka → Matrix (Fin p.S) (Fin p.S) ℂ) (τ : Fin Ka → ℕ)
    (x h : Fin Ka → Fin p.S → ℂ) (z : Fin p.S → ℂ) : Fin p.S → ℂ :=
  (∑ k : Fin Ka, (Pε k * toDelayDiag p (τ k)) *ᵥ (Matrix.diagonal (x k) *ᵥ h k)) + z

theorem fdDemodSignalDiag_def (p : OfdmSystemParams) {Ka : ℕ}
    (Pε : Fin Ka → Matrix (Fin p.S) (Fin p.S) ℂ) (τ : Fin Ka → ℕ)
    (x h : Fin Ka → Fin p.S → ℂ) (z : Fin p.S → ℂ) :
    fdDemodSignalDiag p Pε τ x h z = (∑ k : Fin Ka,
      (Pε k * toDelayDiag p (τ k)) *ᵥ (Matrix.diagonal (x k) *ᵥ h k)) + z := by rfl

@[simp, grind =]
theorem fdDemodSignalDiag_apply (p : OfdmSystemParams) {Ka : ℕ}
    (Pε : Fin Ka → Matrix (Fin p.S) (Fin p.S) ℂ) (τ : Fin Ka → ℕ)
    (x h : Fin Ka → Fin p.S → ℂ) (z : Fin p.S → ℂ) (s : Fin p.S) :
    fdDemodSignalDiag p Pε τ x h z s = (∑ k : Fin Ka,
      ((Pε k * toDelayDiag p (τ k)) *ᵥ (Matrix.diagonal (x k) *ᵥ h k)) s) + z s := by
  simp [fdDemodSignalDiag]

/-- Exact FD demodulation identity connecting `tdReceivedSignal` (`equ-1`) to
`fdDemodSignal` (`equ-2`, `main.tex:122`). -/
theorem partialDftMatrix_mulVec_tdReceivedSignal (p : OfdmSystemParams) {Ka : ℕ}
    (ε : Fin Ka → ℝ) (τ : Fin Ka → ℕ) (t : ℕ)
    (x : Fin Ka → Fin p.S → ℂ) (hTd : Fin Ka → Fin p.Nc → ℂ) (z : Fin p.Nc → ℂ) :
    partialDftMatrix p *ᵥ tdReceivedSignal p ε τ t x hTd z =
      fdDemodSignal p
        (fun k ↦ partialDftMatrix p * cfoTimeDiag p.Nc p.L t (ε k) * (partialDftMatrix p)ᴴ)
        τ x (fun k ↦ Real.sqrt (p.Nc : ℝ) • (partialDftMatrix p *ᵥ hTd k))
        (partialDftMatrix p *ᵥ z) := by
  have hsub (v : Fin p.Nc → ℂ) (s : Fin p.S) :
      (partialDftMatrix p *ᵥ v) s = (dftMatrix p.Nc *ᵥ v) (p.subcarriers s) := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [partialDftMatrix_apply]
  ext s; rw [tdReceivedSignal, Matrix.mulVec_add, Pi.add_apply, fdDemodSignal_apply]
  congr 1; simp_rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsub, dftMatrix_mulVec_circConv, Pi.smul_apply, Complex.real_smul, Pi.mul_apply, ← hsub,
    ← hsub, Pi.smul_apply, Complex.real_smul, show partialDftMatrix p *ᵥ
      ((cfoTimeDiag p.Nc p.L t (ε k) * cyclicDelayMatrix p.Nc (τ k)) *ᵥ
        ((partialDftMatrix p)ᴴ *ᵥ x k)) =
      (partialDftMatrix p * cfoTimeDiag p.Nc p.L t (ε k) * (partialDftMatrix p)ᴴ) *ᵥ
        (toDelayDiag p (τ k) *ᵥ x k) by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, partialDftMatrix_cfo_to_factorization,
      ← Matrix.mulVec_mulVec]]
  ring

/-- End-to-end FD demodulation of CP-padded multipath tap profiles in terms of `fdChannel`. -/
theorem partialDftMatrix_mulVec_tdReceivedSignal_fdChannel (p : OfdmSystemParams)
    (hL_le : p.L ≤ p.Nc) {Ka Lk : ℕ} (ε : Fin Ka → ℝ) (τ : Fin Ka → ℕ) (t : ℕ)
    (x : Fin Ka → Fin p.S → ℂ) (α : Fin Ka → Fin Lk → ℂ) (τl : Fin Ka → Fin Lk → ℕ)
    (hτ_lt : ∀ k l, τl k l < p.L) (z : Fin p.Nc → ℂ) :
    partialDftMatrix p *ᵥ tdReceivedSignal p ε τ t x
        (fun k ↦ padChannelTaps p
          (fun i : Fin p.L ↦ ∑ l : Fin Lk, if (i : ℕ) = τl k l then α k l else 0)) z =
      fdDemodSignal p
        (fun k ↦ partialDftMatrix p * cfoTimeDiag p.Nc p.L t (ε k) * (partialDftMatrix p)ᴴ)
        τ x (fun k ↦ fdChannel p (α k) (τl k)) (partialDftMatrix p *ᵥ z) := by
  rw [partialDftMatrix_mulVec_tdReceivedSignal]; congr 1; funext k
  rw [partialDftMatrix_mulVec_padChannelTaps p hL_le,
    fdChannel_eq_sqrt_mul_partialDftLMatrix p hL_le (α k) (τl k) (hτ_lt k)]

/-- Equivalence of `equ-2` lines 122 and 123 when the ICI matrix `P_{ε_k}` is scalar-diagonal
`pScalar k • 1` (the negligible-ICI regime of `main.tex:151`). -/
theorem fdDemodSignal_eq_diag_of_scalar (p : OfdmSystemParams) {Ka : ℕ}
    (pScalar : Fin Ka → ℂ) (τ : Fin Ka → ℕ)
    (x h : Fin Ka → Fin p.S → ℂ) (z : Fin p.S → ℂ) :
    fdDemodSignal p (fun k ↦ pScalar k • (1 : Matrix (Fin p.S) (Fin p.S) ℂ)) τ x h z =
      fdDemodSignalDiag p (fun k ↦ pScalar k • (1 : Matrix (Fin p.S) (Fin p.S) ℂ)) τ x h z := by
  ext s; rw [fdDemodSignal_apply, fdDemodSignalDiag_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [toDelayDiag, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]; ring

/-- Non-vacuity check: Table 1 FSF carrier count `Nc = 2048` with residual CFO `ε = 0.0133`
satisfies strict ICI attenuation `‖iciKernel 2048 0.0133‖ < 1`. -/
theorem table1_norm_iciKernel_lt_one :
    ‖iciKernel table1FsfParams.Nc (133 / 10000 : ℝ)‖ < 1 := by
  refine norm_iciKernel_lt_one (by decide) fun k hk ↦ ?_
  have h2048 : (table1FsfParams.Nc : ℝ) = 2048 := by norm_num [table1FsfParams]
  rw [h2048] at hk
  rcases (by omega : k ≤ 0 ∨ 1 ≤ k) with hk0 | hk1
  · nlinarith [show (k : ℝ) ≤ 0 from by exact_mod_cast hk0]
  · nlinarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk1]

end Papers.arxiv_2405_11883
