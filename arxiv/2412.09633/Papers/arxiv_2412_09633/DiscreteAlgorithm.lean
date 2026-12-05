module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shantia Yarahmadian, Maryam Rahmani,
   Michael Mazzola, "A Novel Wavelet-base Algorithm for Reconstruction of the Time-Domain
   Impulse Response from Band-limited Scattering Parameters with Applications", arXiv:2412.09633
   (v1), https://arxiv.org/abs/2412.09633. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Sign

/-!
# Discrete Wavelet-Fourier Reconstruction Algorithm and Iterative Stabilization

This module formalizes Sections 6–8 of Yarahmadian, Rahmani, and Mazzola (`arXiv:2412.09633v1`):

1. **Discrete frequency grid and Hermitian conjugate expansion** (Eqs. (20)–(21), (31)–(33)):
   even real part, odd imaginary part, DFT parity (`ZMod.dft_even_iff`, `ZMod.dft_odd_iff`), and
   real-valuedness of `ZMod.dft.symm` on conjugate-symmetric spectra with real DC component
   (`invDFT_hermitianExpand_im_eq_zero`).
2. **Geometric scale grid and coverage bound** (Eqs. (22)–(27)): `scaleAt`, `paulAlpha`,
   `samplingPeriod`, the exact equivalence `scaleCoverage_iff` (Eq. (26)), and the benchmark
   integer witness `n_s = 18` for `N = 1000, ω_N = 100, s_1 = 0.02, ds = 39/80`.
3. **Paul-$m$ wavelet filter, discrete admissibility, `μ_wav` lookup, and `flowchart.png` step**
   (repaired first-iteration Eqs. (28)–(29) and Eqs. (34)–(51)): `paulMu`,
   `paulWaveletFilter`, `cwtRow`, `cwtSum`, `discreteAdmissibility` (`discreteAdmissibility_pos`),
   continuous clamped piecewise-linear lookup `muWavInterp`, `37`-entry sample tables
   (`defaultTabVal`, `defaultTabMu`), `cwtReconstructZeroMean`, `reconstructTimeWithDC`,
   `clampedSpectrum`, and `reconstructStep` (where step `0 → 1`, `paperAlgoTime ... 0` =
   `reconstructTimeWithDC ... 0`, implements the well-typed row-wise Hadamard inverse CWT
   repairing Eqs. (28)–(29)).
4. **DC update rules and iterative stabilization** (Eq. (30), Eqs. (57)–(59)):
   first-iteration rule `dcUpdateEq30`, iterative rule `dcUpdateSigned`, the paper's actual
   iterative sequence (`paperAlgoDC`, `paperAlgoTime`, `paperAlgoDFT`, `paperAlgoClamped`),
   non-DC clamping stability (`paperAlgoClamped_nonDC`), real-valuedness of the clamped inverse
   DFT (`paperAlgoClamped_invDFT_im_eq_zero`), one-step stabilization from `n ≥ 1`
   (`dcUpdateSigned_reconstructStep_stabilizes`, `paperAlgoDC_stabilizes_from_one`,
   `paperAlgo_stabilizes_from_one`), and the end-to-end instantiation
   `discreteAlgo_end_to_end_witness`.

## Formalization Notes

Accommodates structural repairs documented in `README.md#formalization-notes` and refuted in
`Papers/arxiv_2412_09633/AlgorithmErrataCounterexamples.lean`:
- Eqs. (28)–(29) (`RYM10.tex:417–447`): literal `[\Psi_{ij}^1]` (`eq29PsiMatrix`) zeros columns
  `3..2N+1`, places `ω_N` in column `2`, carries growing `e^{s_k ω_j}` weights (with a row-2 `s_1`
  subscript typo), yields an `n_s`-vector instead of `n_s` length-`(2N + 1)` frequency rows for
  `iFFT`, and multiplies `iFFT` by an outer continuous-style `∑_a ∑_b` kernel; repaired at step
  `0 → 1` via `reconstructTimeWithDC ... 0` (`paperAlgoTime ... 0`).
- Eqs. (42)–(45), (51): uniform `2N + 1` indexing on `ZMod (2 * N + 1)`, outer zero-mean
  subtraction in `cwtReconstructZeroMean`, and exact inverse-DFT DC weight `dcVal / (2N + 1)`
  in `reconstructTimeWithDC`.
- Eqs. (47)–(48): well-typed frequency-bin sum `wDelta` repairing the colliding index `k`.
- Eqs. (49)–(50): continuous clamped piecewise-linear interpolation `muWavInterp` across
  `[tabVal i, tabVal (i + 1)]`.
- Section 7/8 (`RYM10.tex:656–678`): because `reconstructTimeWithDC` shifts by a constant in `j`,
  non-DC DFT bins are invariant in `dcVal` and `dcUpdateSigned` produces zero increment for `n ≥ 1`.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_09633

open Complex Real
open scoped BigOperators ZMod

/-! ### 1. Discrete Frequency Grid and Hermitian Conjugate Expansion -/

/-- Uniform discrete frequency grid `ω_j = j * Δω`. -/
def freqGrid (dω : ℝ) (j : ℕ) : ℝ := (j : ℝ) * dω

theorem freqGrid_def (dω : ℝ) (j : ℕ) : freqGrid dω j = (j : ℝ) * dω := by rfl

@[simp]
theorem freqGrid_zero (dω : ℝ) : freqGrid dω 0 = 0 := by simp [freqGrid]

@[simp]
theorem freqGrid_succ_sub (dω : ℝ) (j : ℕ) : freqGrid dω (j + 1) - freqGrid dω j = dω := by
  simp [freqGrid]; ring

theorem freqGrid_pos {dω : ℝ} (hdω : 0 < dω) {j : ℕ} (hj : 1 ≤ j) : 0 < freqGrid dω j :=
  mul_pos (Nat.cast_pos.mpr hj) hdω

theorem freqGrid_strictMono {dω : ℝ} (hdω : 0 < dω) : StrictMono (freqGrid dω) := fun _ _ h ↦
  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hdω

/-- Hermitian conjugate-symmetric expansion of `X : Fin N → ℂ` onto `ZMod (2 * N + 1)` with
real DC entry `c₀` at `0`, `X` on `1..N`, and `conj(X)` reversed on `N + 1..2 * N`
(Eqs. (21), (32)). -/
def hermitianExpandWithDC {N : ℕ} (c₀ : ℝ) (X : Fin N → ℂ) (j : ZMod (2 * N + 1)) : ℂ :=
  if h0 : j.val = 0 then (c₀ : ℂ)
  else if hpos : j.val ≤ N then
    X ⟨j.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos) hpos⟩
  else starRingEnd ℂ (X ⟨2 * N - j.val, by have := j.val_lt; omega⟩)

theorem hermitianExpandWithDC_def {N : ℕ} (c₀ : ℝ) (X : Fin N → ℂ) :
    hermitianExpandWithDC c₀ X = fun j : ZMod (2 * N + 1) ↦
      if h0 : j.val = 0 then (c₀ : ℂ)
      else if hpos : j.val ≤ N then
        X ⟨j.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos) hpos⟩
      else starRingEnd ℂ (X ⟨2 * N - j.val, by have := j.val_lt; omega⟩) := by rfl

@[simp]
theorem hermitianExpandWithDC_zero {N : ℕ} (c₀ : ℝ) (X : Fin N → ℂ) :
    hermitianExpandWithDC c₀ X 0 = (c₀ : ℂ) := by simp [hermitianExpandWithDC]

theorem hermitianExpandWithDC_posBin {N : ℕ} (c₀ : ℝ) (X : Fin N → ℂ)
    {j : ZMod (2 * N + 1)} (h0 : 1 ≤ j.val) (hpos : j.val ≤ N) :
    hermitianExpandWithDC c₀ X j =
      X ⟨j.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.one_pos) hpos⟩ := by
  have hne : j.val ≠ 0 := by omega
  simp [hermitianExpandWithDC, hne, hpos]

theorem hermitianExpandWithDC_negBin {N : ℕ} (c₀ : ℝ) (X : Fin N → ℂ)
    {j : ZMod (2 * N + 1)} (hneg : N < j.val) :
    hermitianExpandWithDC c₀ X j =
      starRingEnd ℂ (X ⟨2 * N - j.val, by have := j.val_lt; omega⟩) := by
  have hne : j.val ≠ 0 := by omega
  have hnot : ¬ j.val ≤ N := by omega
  simp [hermitianExpandWithDC, hne, hnot]

/-- Zero-DC Hermitian conjugate-symmetric expansion (`c₀ = 0`, Eq. (21)). -/
def hermitianExpand {N : ℕ} (X : Fin N → ℂ) : ZMod (2 * N + 1) → ℂ := hermitianExpandWithDC 0 X

theorem hermitianExpand_def {N : ℕ} (X : Fin N → ℂ) :
    hermitianExpand X = hermitianExpandWithDC 0 X := by rfl

@[simp]
theorem hermitianExpand_zero {N : ℕ} (X : Fin N → ℂ) : hermitianExpand X 0 = 0 := by
  simp [hermitianExpand]

/-- Conjugate symmetry `Φ(-j) = conj(Φ(j))` for `hermitianExpandWithDC`. -/
theorem hermitianExpandWithDC_neg {N : ℕ} (c₀ : ℝ) (X : Fin N → ℂ)
    (j : ZMod (2 * N + 1)) :
    hermitianExpandWithDC c₀ X (-j) = starRingEnd ℂ (hermitianExpandWithDC c₀ X j) := by
  by_cases hj0 : j = 0
  · subst hj0; simp [hermitianExpandWithDC_zero]
  · have hval_pos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦
      hj0 (ZMod.val_injective (2 * N + 1) (by simpa using h))
    have hval_lt : j.val < 2 * N + 1 := j.val_lt
    have hneg_val : (-j).val = 2 * N + 1 - j.val := @ZMod.val_neg_of_ne_zero _ _ j ⟨hj0⟩
    by_cases hpos : j.val ≤ N
    · have hneg_gt : N < (-j).val := by omega
      rw [hermitianExpandWithDC_posBin c₀ X hval_pos hpos,
        hermitianExpandWithDC_negBin c₀ X hneg_gt]
      exact congrArg (starRingEnd ℂ) (congrArg X (Fin.ext (by dsimp only; omega)))
    · have hneg_pos : 1 ≤ (-j).val := by omega
      have hneg_le : (-j).val ≤ N := by omega
      rw [hermitianExpandWithDC_negBin c₀ X (j := j) (by omega),
        hermitianExpandWithDC_posBin c₀ X (j := -j) hneg_pos hneg_le, starRingEnd_self_apply]
      exact congrArg X (Fin.ext (by dsimp only; omega))

theorem hermitianExpand_neg {N : ℕ} (X : Fin N → ℂ) (j : ZMod (2 * N + 1)) :
    hermitianExpand X (-j) = starRingEnd ℂ (hermitianExpand X j) :=
  hermitianExpandWithDC_neg 0 X j

/-- The real part of `hermitianExpandWithDC` is even on `ZMod (2 * N + 1)`. -/
theorem hermitianExpandWithDC_even_re {N : ℕ} (c₀ : ℝ) (X : Fin N → ℂ) :
    Function.Even (fun j ↦ ((hermitianExpandWithDC c₀ X j).re : ℂ)) := by
  intro j; dsimp only; rw [hermitianExpandWithDC_neg, Complex.conj_re]

theorem hermitianExpand_even_re {N : ℕ} (X : Fin N → ℂ) :
    Function.Even (fun j ↦ ((hermitianExpand X j).re : ℂ)) :=
  hermitianExpandWithDC_even_re 0 X

/-- The imaginary part of `hermitianExpandWithDC` is odd on `ZMod (2 * N + 1)`. -/
theorem hermitianExpandWithDC_odd_im {N : ℕ} (c₀ : ℝ) (X : Fin N → ℂ) :
    Function.Odd (fun j ↦ ((hermitianExpandWithDC c₀ X j).im : ℂ)) := by
  intro j; dsimp only; rw [hermitianExpandWithDC_neg, Complex.conj_im, Complex.ofReal_neg]

theorem hermitianExpand_odd_im {N : ℕ} (X : Fin N → ℂ) :
    Function.Odd (fun j ↦ ((hermitianExpand X j).im : ℂ)) :=
  hermitianExpandWithDC_odd_im 0 X

/-- The DFT of the real part of `hermitianExpandWithDC` is even. -/
theorem dft_hermitianExpandWithDC_re_even {N : ℕ} (c₀ : ℝ) (X : Fin N → ℂ) :
    Function.Even (ZMod.dft (fun j ↦ ((hermitianExpandWithDC c₀ X j).re : ℂ))) :=
  ZMod.dft_even_iff.mpr (hermitianExpandWithDC_even_re c₀ X)

/-- The DFT of the imaginary part of `hermitianExpandWithDC` is odd. -/
theorem dft_hermitianExpandWithDC_im_odd {N : ℕ} (c₀ : ℝ) (X : Fin N → ℂ) :
    Function.Odd (ZMod.dft (fun j ↦ ((hermitianExpandWithDC c₀ X j).im : ℂ))) :=
  ZMod.dft_odd_iff.mpr (hermitianExpandWithDC_odd_im c₀ X)

private theorem starRingEnd_stdAddChar {M : ℕ} [NeZero M] (x : ZMod M) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv ZMod.toCircle x]

/-- The inverse DFT of any conjugate-symmetric spectrum `Φ : ZMod M → ℂ`
(`Φ(-j) = conj(Φ(j))`) is strictly real-valued. -/
theorem invDFT_im_eq_zero_of_hermitian {M : ℕ} [NeZero M] {Φ : ZMod M → ℂ}
    (hΦ : ∀ j, Φ (-j) = starRingEnd ℂ (Φ j)) (k : ZMod M) :
    (ZMod.dft.symm Φ k).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ZMod.invDFT_apply, smul_eq_mul, map_mul, map_inv₀,
    Complex.conj_natCast, map_sum]
  congr 1
  have hsum : (∑ j : ZMod M, starRingEnd ℂ (ZMod.stdAddChar (j * k) • Φ j)) =
      ∑ j : ZMod M, ZMod.stdAddChar ((-j) * k) • Φ (-j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, map_mul, starRingEnd_stdAddChar, ← hΦ j, smul_eq_mul, neg_mul]
  rw [hsum]
  exact Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ fun j ↦ rfl

/-- Step 1 of Section 6: the inverse DFT of the Hermitian expansion with real DC component is
strictly real-valued. -/
theorem invDFT_hermitianExpandWithDC_im_eq_zero {N : ℕ} (c₀ : ℝ) (X : Fin N → ℂ)
    (k : ZMod (2 * N + 1)) : (ZMod.dft.symm (hermitianExpandWithDC c₀ X) k).im = 0 :=
  invDFT_im_eq_zero_of_hermitian (hermitianExpandWithDC_neg c₀ X) k

/-- Step 1 of Section 6 (Eq. (21)): the inverse DFT of `hermitianExpand X` is real-valued. -/
theorem invDFT_hermitianExpand_im_eq_zero {N : ℕ} (X : Fin N → ℂ) (k : ZMod (2 * N + 1)) :
    (ZMod.dft.symm (hermitianExpand X) k).im = 0 :=
  invDFT_hermitianExpandWithDC_im_eq_zero 0 X k

/-! ### 2. Geometric Scale Grid and Coverage Bound (Eqs. (22)–(27)) -/

/-- Geometric wavelet scale sequence `s_k = s₁ * 2^(k * ds)` (Eqs. (22)–(23)). -/
noncomputable def scaleAt (s₁ ds : ℝ) (k : ℕ) : ℝ := s₁ * (2 : ℝ) ^ ((k : ℝ) * ds)

theorem scaleAt_def (s₁ ds : ℝ) (k : ℕ) :
    scaleAt s₁ ds k = s₁ * (2 : ℝ) ^ ((k : ℝ) * ds) := by rfl

@[simp]
theorem scaleAt_zero (s₁ ds : ℝ) : scaleAt s₁ ds 0 = s₁ := by simp [scaleAt]

theorem scaleAt_pos {s₁ : ℝ} (hs₁ : 0 < s₁) (ds : ℝ) (k : ℕ) : 0 < scaleAt s₁ ds k :=
  mul_pos hs₁ (Real.rpow_pos_of_pos two_pos _)

theorem scaleAt_strictMono {s₁ ds : ℝ} (hs₁ : 0 < s₁) (hds : 0 < ds) :
    StrictMono (scaleAt s₁ ds) := fun _ _ hab ↦ mul_lt_mul_of_pos_left
  (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hds))
  hs₁

/-- Paul-$m$ wavelet spectrum normalization constant `α` (Eq. (24)). -/
noncomputable def paulAlpha (dω : ℝ) (N m : ℕ) : ℝ :=
  Real.sqrt dω * Real.sqrt (2 * (N : ℝ) - 1) * (2 ^ m : ℝ) /
    Real.sqrt (((m * (2 * m - 1).factorial : ℕ) : ℝ))

theorem paulAlpha_def (dω : ℝ) (N m : ℕ) :
    paulAlpha dω N m = Real.sqrt dω * Real.sqrt (2 * (N : ℝ) - 1) * (2 ^ m : ℝ) /
      Real.sqrt (((m * (2 * m - 1).factorial : ℕ) : ℝ)) := by rfl

theorem paulAlpha_pos {dω : ℝ} (hdω : 0 < dω) {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    0 < paulAlpha dω N m := by
  rw [paulAlpha_def]
  have h2N : 0 < 2 * (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; linarith
  have hfac : 0 < ((m * (2 * m - 1).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hm (Nat.factorial_pos _))
  exact div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr hdω) (Real.sqrt_pos.mpr h2N))
    (pow_pos two_pos m)) (Real.sqrt_pos.mpr hfac)

/-- Time-domain sampling period `T_s = 2π / Δω` (Eq. (25)). -/
noncomputable def samplingPeriod (dω : ℝ) : ℝ := 2 * Real.pi / dω

theorem samplingPeriod_def (dω : ℝ) : samplingPeriod dω = 2 * Real.pi / dω := by rfl

theorem samplingPeriod_pos {dω : ℝ} (hdω : 0 < dω) : 0 < samplingPeriod dω :=
  div_pos (mul_pos two_pos Real.pi_pos) hdω

/-- Default first scale `s₁ = 0.02` from Eqs. (22) and (27). -/
noncomputable def defaultFirstScale : ℝ := 1 / 50

theorem defaultFirstScale_def : defaultFirstScale = 1 / 50 := by rfl

/-- Default dyadic fractional step `ds = 39 / 80 = 0.4875` from Eq. (25). -/
noncomputable def defaultScaleStep : ℝ := 39 / 80

theorem defaultScaleStep_def : defaultScaleStep = 39 / 80 := by rfl

/-- Exact scale-coverage equivalence (Eqs. (25)–(26)):
`s₁ * 2^(n_s * ds) ≤ N / ω_N` if and only if `n_s ≤ ln(N / (s₁ * ω_N)) / (ds * ln 2)`. -/
theorem scaleCoverage_iff {s₁ ds ωN : ℝ} (hs₁ : 0 < s₁) (hds : 0 < ds) (hωN : 0 < ωN)
    {N : ℕ} (hN : 0 < N) (n_s : ℕ) :
    scaleAt s₁ ds n_s ≤ (N : ℝ) / ωN ↔
      (n_s : ℝ) ≤ Real.log ((N : ℝ) / (s₁ * ωN)) / (ds * Real.log 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : 0 < ds * Real.log 2 := mul_pos hds (Real.log_pos one_lt_two)
  have hrat : 0 < (N : ℝ) / (s₁ * ωN) := div_pos hN_pos (mul_pos hs₁ hωN)
  rw [scaleAt_def, ← le_div_iff₀' hs₁, div_div, mul_comm ωN s₁]
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos two_pos _) hrat,
    Real.log_rpow two_pos, mul_assoc, ← le_div_iff₀ hden]

/-- Integer scale-coverage witness for `N = 1000`, `ω_N = 100`, `s₁ = 0.02`, `ds = 39/80`:
`n_s = 18` satisfies both sides of Eq. (26). -/
theorem scaleCoverage_example_18 :
    scaleAt defaultFirstScale defaultScaleStep 18 ≤ (1000 : ℝ) / 100 ∧
      (18 : ℝ) ≤ Real.log ((1000 : ℝ) / (defaultFirstScale * 100)) /
        (defaultScaleStep * Real.log 2) := by
  have hs1 : (0 : ℝ) < defaultFirstScale := by simp [defaultFirstScale]
  have hds : (0 : ℝ) < defaultScaleStep := by simp [defaultScaleStep]
  have h1 : scaleAt defaultFirstScale defaultScaleStep 18 ≤ (1000 : ℝ) / 100 := by
    rw [scaleAt_def, defaultFirstScale, defaultScaleStep]
    have hpow : (2 : ℝ) ^ (((18 : ℕ) : ℝ) * (39 / 80)) ≤ 500 := by
      rw [show (((18 : ℕ) : ℝ) * (39 / 80)) = (351 : ℝ) / 40 by norm_num,
        ← Real.rpow_le_rpow_iff (Real.rpow_nonneg two_pos.le _) (by norm_num)
          (by norm_num : (0 : ℝ) < 40), ← Real.rpow_mul two_pos.le,
        show (351 : ℝ) / 40 * 40 = ((351 : ℕ) : ℝ) by norm_num,
        show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      have h37 : (2 : ℝ) ^ 37 ≤ 5 ^ 16 := by norm_num
      have h12 : (2 : ℝ) ^ 12 ≤ 5 ^ 8 := by norm_num
      have hL : (2 : ℝ) ^ 351 = 2 ^ 80 * ((2 ^ 37) ^ 7 * 2 ^ 12) := by
        rw [show (351 : ℕ) = 80 + (37 * 7 + 12) by norm_num, pow_add, pow_add, pow_mul]
      have hR : (500 : ℝ) ^ 40 = 2 ^ 80 * ((5 ^ 16) ^ 7 * 5 ^ 8) := by
        rw [show (500 : ℝ) = 2 ^ 2 * 5 ^ 3 by norm_num, mul_pow, ← pow_mul, ← pow_mul,
          show 2 * 40 = 80 by norm_num, show 3 * 40 = 16 * 7 + 8 by norm_num, pow_add, pow_mul]
      rw [hL, hR]; gcongr
    linarith
  exact ⟨h1, (scaleCoverage_iff hs1 hds (by norm_num) (Nat.zero_lt_succ 999) 18).mp h1⟩

/-- Note on Eq. (27): for `N = 1000, ω_N = 100, s₁ = 0.02, ds = 39/80`, `n_s = 20` strictly
exceeds the Eq. (26) threshold `≈ 18.391`. -/
theorem scaleCoverage_example_20_gt :
    (1000 : ℝ) / 100 < scaleAt defaultFirstScale defaultScaleStep 20 := by
  rw [scaleAt_def, defaultFirstScale, defaultScaleStep]
  have h500 : (500 : ℝ) < (2 : ℝ) ^ (((20 : ℕ) : ℝ) * (39 / 80)) := by
    rw [show (((20 : ℕ) : ℝ) * (39 / 80)) = (39 : ℝ) / 4 by norm_num,
      ← Real.rpow_lt_rpow_iff (by norm_num) (Real.rpow_nonneg two_pos.le _)
        (by norm_num : (0 : ℝ) < 4), ← Real.rpow_mul two_pos.le]
    norm_num
  linarith

/-! ### 3. Paul-$m$ Wavelet Filter `WFT`, Discrete Admissibility `C`, and `μ_wav` Lookup -/

/-- Paul-$m$ wavelet filter scale prefactor `μ_k` (Eq. (35)). -/
noncomputable def paulMu (dω : ℝ) (N m : ℕ) (s_k : ℝ) : ℝ :=
  Real.sqrt (dω * (2 * (N : ℝ) + 1)) *
    Real.sqrt (s_k / ((m : ℝ) * ((2 * m - 1).factorial : ℝ)))

theorem paulMu_def (dω : ℝ) (N m : ℕ) (s_k : ℝ) :
    paulMu dω N m s_k = Real.sqrt (dω * (2 * (N : ℝ) + 1)) *
      Real.sqrt (s_k / ((m : ℝ) * ((2 * m - 1).factorial : ℝ))) := by rfl

theorem paulMu_pos {dω : ℝ} (hdω : 0 < dω) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) {s_k : ℝ}
    (hs : 0 < s_k) : 0 < paulMu dω N m s_k := by
  rw [paulMu_def]
  exact mul_pos (Real.sqrt_pos.mpr (mul_pos hdω (by positivity)))
    (Real.sqrt_pos.mpr (div_pos hs
      (mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr (Nat.factorial_pos _)))))

/-- Paul-$m$ wavelet frequency-domain filter row `WFT_{k, j}` (Eqs. (34), (36)), supported on
positive bins `1 ≤ j.val ≤ N` and zero on DC (`0`) and negative bins (`N + 1..2N`). -/
noncomputable def paulWaveletFilter (dω : ℝ) (N m : ℕ) (s_k : ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (j : ZMod (2 * N + 1)) : ℂ :=
  if 1 ≤ j.val ∧ j.val ≤ N then
    ((paulMu dω N m s_k * (s_k * ω j) ^ m * Real.exp (-(s_k * ω j)) : ℝ) : ℂ)
  else 0

theorem paulWaveletFilter_def (dω : ℝ) (N m : ℕ) (s_k : ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (j : ZMod (2 * N + 1)) :
    paulWaveletFilter dω N m s_k ω j =
      if 1 ≤ j.val ∧ j.val ≤ N then
        ((paulMu dω N m s_k * (s_k * ω j) ^ m * Real.exp (-(s_k * ω j)) : ℝ) : ℂ)
      else 0 := by rfl

@[simp]
theorem paulWaveletFilter_zero (dω : ℝ) (N m : ℕ) (s_k : ℝ) (ω : ZMod (2 * N + 1) → ℝ) :
    paulWaveletFilter dω N m s_k ω 0 = 0 := by simp [paulWaveletFilter]

theorem paulWaveletFilter_negBin (dω : ℝ) (N m : ℕ) (s_k : ℝ) (ω : ZMod (2 * N + 1) → ℝ)
    {j : ZMod (2 * N + 1)} (hj : N < j.val) : paulWaveletFilter dω N m s_k ω j = 0 := by
  have hnot : ¬ (1 ≤ j.val ∧ j.val ≤ N) := by omega
  simp [paulWaveletFilter, hnot]

theorem paulWaveletFilter_posBin_re_pos {dω : ℝ} (hdω : 0 < dω) (N : ℕ) {m : ℕ}
    (hm : 1 ≤ m) {s_k : ℝ} (hs : 0 < s_k) {ω : ZMod (2 * N + 1) → ℝ}
    {j : ZMod (2 * N + 1)} (h1 : 1 ≤ j.val) (h2 : j.val ≤ N) (hω : 0 < ω j) :
    0 < (paulWaveletFilter dω N m s_k ω j).re := by
  have hcond : 1 ≤ j.val ∧ j.val ≤ N := ⟨h1, h2⟩
  simp only [paulWaveletFilter, hcond, and_self, ↓reduceIte, Complex.ofReal_re]
  exact mul_pos (mul_pos (paulMu_pos hdω N hm hs) (pow_pos (mul_pos hs hω) m)) (Real.exp_pos _)

theorem paulWaveletFilter_posBin_re_nonneg (dω : ℝ) (N m : ℕ) {s_k : ℝ} (hs : 0 ≤ s_k)
    {ω : ZMod (2 * N + 1) → ℝ} (hω : ∀ j, 1 ≤ j.val → j.val ≤ N → 0 ≤ ω j)
    (j : ZMod (2 * N + 1)) : 0 ≤ (paulWaveletFilter dω N m s_k ω j).re := by
  by_cases hcond : 1 ≤ j.val ∧ j.val ≤ N
  · simp only [paulWaveletFilter, hcond, and_self, ↓reduceIte, Complex.ofReal_re]
    have hmu : 0 ≤ paulMu dω N m s_k := by
      rw [paulMu_def]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact mul_nonneg (mul_nonneg hmu (pow_nonneg (mul_nonneg hs (hω j hcond.1 hcond.2)) m))
      (Real.exp_pos _).le
  · simp [paulWaveletFilter, hcond]

/-- Single scale row `W_{r,k}` of the discrete wavelet reconstruction (Eq. (38)). -/
noncomputable def cwtRow (dω : ℝ) (N m : ℕ) (s_k : ℝ) (ω : ZMod (2 * N + 1) → ℝ)
    (Xhat : ZMod (2 * N + 1) → ℂ) (j : ZMod (2 * N + 1)) : ℝ :=
  (ZMod.dft.symm (fun i ↦ paulWaveletFilter dω N m s_k ω i * Xhat i) j).re

theorem cwtRow_def (dω : ℝ) (N m : ℕ) (s_k : ℝ) (ω : ZMod (2 * N + 1) → ℝ)
    (Xhat : ZMod (2 * N + 1) → ℂ) (j : ZMod (2 * N + 1)) :
    cwtRow dω N m s_k ω Xhat j =
      (ZMod.dft.symm (fun i ↦ paulWaveletFilter dω N m s_k ω i * Xhat i) j).re := by rfl

/-- Scale-weighted inverse CWT sum `Sum_j` (Eq. (41)). -/
noncomputable def cwtSum {n_s : ℕ} (dω : ℝ) (N m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (Xhat : ZMod (2 * N + 1) → ℂ) (j : ZMod (2 * N + 1)) : ℝ :=
  ∑ k : Fin n_s, cwtRow dω N m (S k) ω Xhat j / Real.sqrt (S k)

theorem cwtSum_def {n_s : ℕ} (dω : ℝ) (N m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (Xhat : ZMod (2 * N + 1) → ℂ) (j : ZMod (2 * N + 1)) :
    cwtSum dω N m S ω Xhat j =
      ∑ k : Fin n_s, cwtRow dω N m (S k) ω Xhat j / Real.sqrt (S k) := by rfl

/-- Since `paulWaveletFilter` vanishes at DC bin `0`, `cwtRow` depends only on non-DC bins. -/
theorem cwtRow_hermitianExpandWithDC_eq {N : ℕ} (dω : ℝ) (m : ℕ) (s_k : ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (c₀ c₁ : ℝ) (X : Fin N → ℂ) (j : ZMod (2 * N + 1)) :
    cwtRow dω N m s_k ω (hermitianExpandWithDC c₀ X) j =
      cwtRow dω N m s_k ω (hermitianExpandWithDC c₁ X) j := by
  have hfn : (fun i ↦ paulWaveletFilter dω N m s_k ω i * hermitianExpandWithDC c₀ X i) =
      fun i ↦ paulWaveletFilter dω N m s_k ω i * hermitianExpandWithDC c₁ X i := by
    ext i; by_cases hi : i = 0
    · subst hi; simp [paulWaveletFilter_zero]
    · have hi_val : i.val ≠ 0 := fun h ↦ hi (ZMod.val_injective (2 * N + 1) (by simpa using h))
      simp [hermitianExpandWithDC, hi_val]
  simp only [cwtRow, hfn]

theorem cwtSum_hermitianExpandWithDC_eq {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (c₀ c₁ : ℝ) (X : Fin N → ℂ) (j : ZMod (2 * N + 1)) :
    cwtSum dω N m S ω (hermitianExpandWithDC c₀ X) j =
      cwtSum dω N m S ω (hermitianExpandWithDC c₁ X) j := by
  simp only [cwtSum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [cwtRow_hermitianExpandWithDC_eq]

/-- Discrete scale average `WΔ_k = (2 * N + 1)⁻¹ * ∑ j, WFT_{k, j}` (repaired Eq. (47),
replacing the source's colliding `k`-sum over `1..2N+1` with the well-typed frequency-bin
average over `j : ZMod (2 * N + 1)`). -/
noncomputable def wDelta (dω : ℝ) (N m : ℕ) (s_k : ℝ) (ω : ZMod (2 * N + 1) → ℝ) : ℂ :=
  ((2 * N + 1 : ℂ)⁻¹) * ∑ j : ZMod (2 * N + 1), paulWaveletFilter dω N m s_k ω j

theorem wDelta_def (dω : ℝ) (N m : ℕ) (s_k : ℝ) (ω : ZMod (2 * N + 1) → ℝ) :
    wDelta dω N m s_k ω =
      ((2 * N + 1 : ℂ)⁻¹) * ∑ j : ZMod (2 * N + 1), paulWaveletFilter dω N m s_k ω j := by
  rfl

/-- Scale admissibility contribution `D_k = Re(WΔ_k) / √s_k` (Eq. (47)). -/
noncomputable def admissibilityTerm (dω : ℝ) (N m : ℕ) (s_k : ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) : ℝ :=
  (wDelta dω N m s_k ω).re / Real.sqrt s_k

theorem admissibilityTerm_def (dω : ℝ) (N m : ℕ) (s_k : ℝ) (ω : ZMod (2 * N + 1) → ℝ) :
    admissibilityTerm dω N m s_k ω = (wDelta dω N m s_k ω).re / Real.sqrt s_k := by rfl

/-- Discrete admissibility constant `C = ∑_k D_k` (repaired Eq. (48), summing over scale
index `k : Fin n_s` using the well-typed frequency-bin average `wDelta` from Eq. (47)
rather than Eq. (48)'s colliding `k`-over-`k` summation). -/
noncomputable def discreteAdmissibility {n_s : ℕ} (dω : ℝ) (N m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) : ℝ :=
  ∑ k : Fin n_s, admissibilityTerm dω N m (S k) ω

theorem discreteAdmissibility_def {n_s : ℕ} (dω : ℝ) (N m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) :
    discreteAdmissibility dω N m S ω = ∑ k : Fin n_s, admissibilityTerm dω N m (S k) ω := by rfl

/-- Positivity of the discrete admissibility constant `C` under standard positive grid,
scale, and wavelet order assumptions. -/
theorem discreteAdmissibility_pos {n_s N m : ℕ} (hn : 1 ≤ n_s) (hN : 1 ≤ N) (hm : 1 ≤ m)
    {dω : ℝ} (hdω : 0 < dω) {S : Fin n_s → ℝ} (hS : ∀ k, 0 < S k)
    {ω : ZMod (2 * N + 1) → ℝ} (hω : ∀ j : ZMod (2 * N + 1), 1 ≤ j.val → j.val ≤ N → 0 < ω j) :
    0 < discreteAdmissibility dω N m S ω := by
  have : Nonempty (Fin n_s) := ⟨⟨0, hn⟩⟩
  refine Finset.sum_pos (fun k _ ↦ div_pos ?_ (Real.sqrt_pos.mpr (hS k))) Finset.univ_nonempty
  have hwd : (wDelta dω N m (S k) ω).re = ((2 * (N : ℝ) + 1)⁻¹) *
      ∑ j : ZMod (2 * N + 1), (paulWaveletFilter dω N m (S k) ω j).re := by
    rw [wDelta, show ((2 * N + 1 : ℂ)⁻¹) = (((2 * (N : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
  rw [hwd]
  refine mul_pos (inv_pos.mpr (by positivity)) ?_
  have h1val : (1 : ZMod (2 * N + 1)).val = 1 := ZMod.val_one'' (by omega : 2 * N + 1 ≠ 1)
  refine Finset.sum_pos' (fun j _ ↦ paulWaveletFilter_posBin_re_nonneg dω N m (hS k).le
    (fun j h1 h2 ↦ (hω j h1 h2).le) j) ⟨1, Finset.mem_univ 1, ?_⟩
  exact paulWaveletFilter_posBin_re_pos hdω N hm (hS k) (by omega) (by omega)
    (hω 1 (by omega) (by omega))

private theorem segFrac_eq_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    max 0 (min 1 ((x - a) / (b - a))) = 0 := by
  have hdiv : (x - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le
  simp [min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]

private theorem segFrac_eq_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    max 0 (min 1 ((x - a) / (b - a))) = 1 := by
  have hdiv : 1 ≤ (x - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  simp [min_eq_left hdiv]

private theorem segFrac_eq_ratio {a b x : ℝ} (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b) :
    max 0 (min 1 ((x - a) / (b - a))) = (x - a) / (b - a) := by
  have h0 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hxa) (sub_pos.mpr hab).le
  have h1 : (x - a) / (b - a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
  simp [min_eq_right h1, max_eq_right h0]

/-- Repaired continuous clamped piecewise-linear lookup interpolation for `μ_wav` across
`[tabVal i, tabVal (i + 1)]`. Differs from literal Eqs. (49)–(50), which omit `|·|` around
`tab_val - m`, return `tab_val(index)` on `min < √ε`, and interpolate over
`[index - 1, index + 1]`. -/
noncomputable def muWavInterp {L : ℕ} (tabVal tabMu : Fin L → ℝ) (m : ℝ) : ℝ :=
  if hL : 0 < L then
    tabMu ⟨0, hL⟩ + ∑ i : Fin (L - 1),
      max 0 (min 1 ((m - tabVal ⟨i.1, by have := i.2; omega⟩) /
        (tabVal ⟨i.1 + 1, by have := i.2; omega⟩ - tabVal ⟨i.1, by have := i.2; omega⟩))) *
        (tabMu ⟨i.1 + 1, by have := i.2; omega⟩ - tabMu ⟨i.1, by have := i.2; omega⟩)
  else 0

theorem muWavInterp_def {L : ℕ} (tabVal tabMu : Fin L → ℝ) (m : ℝ) :
    muWavInterp tabVal tabMu m =
      if hL : 0 < L then
        tabMu ⟨0, hL⟩ + ∑ i : Fin (L - 1),
          max 0 (min 1 ((m - tabVal ⟨i.1, by have := i.2; omega⟩) /
            (tabVal ⟨i.1 + 1, by have := i.2; omega⟩ - tabVal ⟨i.1, by have := i.2; omega⟩))) *
            (tabMu ⟨i.1 + 1, by have := i.2; omega⟩ - tabMu ⟨i.1, by have := i.2; omega⟩)
      else 0 := by rfl

/-- `muWavInterp` is continuous everywhere on `ℝ`. -/
theorem continuous_muWavInterp {L : ℕ} (tabVal tabMu : Fin L → ℝ) :
    Continuous (muWavInterp tabVal tabMu) := by
  by_cases hL : 0 < L
  · have hfn : muWavInterp tabVal tabMu = fun m ↦ tabMu ⟨0, hL⟩ + ∑ i : Fin (L - 1),
        max 0 (min 1 ((m - tabVal ⟨i.1, by have := i.2; omega⟩) /
          (tabVal ⟨i.1 + 1, by have := i.2; omega⟩ - tabVal ⟨i.1, by have := i.2; omega⟩))) *
          (tabMu ⟨i.1 + 1, by have := i.2; omega⟩ - tabMu ⟨i.1, by have := i.2; omega⟩) := by
      ext m; simp [muWavInterp, hL]
    rw [hfn]; refine continuous_const.add ?_
    induction (Finset.univ : Finset (Fin (L - 1))) using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((continuous_const.max (continuous_const.min
        ((continuous_id.sub continuous_const).div_const _))).mul continuous_const).add ih
  · have hfn : muWavInterp tabVal tabMu = fun _ ↦ 0 := by ext m; simp [muWavInterp, hL]
    rw [hfn]; exact continuous_const

private theorem sum_prefix_telescope {L : ℕ} (hL : 0 < L) (f : Fin L → ℝ) :
    ∀ k : ℕ, (hk : k < L) →
      f ⟨0, hL⟩ + ∑ i : Fin (L - 1), (if i.1 < k then
        f ⟨i.1 + 1, by have := i.2; omega⟩ - f ⟨i.1, by have := i.2; omega⟩ else 0) = f ⟨k, hk⟩
  | 0, hk => by simp
  | k + 1, hk => by
    have ih := sum_prefix_telescope hL f k (by omega)
    let ik : Fin (L - 1) := ⟨k, by omega⟩
    have hsplit : (∑ i : Fin (L - 1), (if i.1 < k + 1 then
        f ⟨i.1 + 1, by have := i.2; omega⟩ - f ⟨i.1, by have := i.2; omega⟩ else 0)) -
        (∑ i : Fin (L - 1), (if i.1 < k then
          f ⟨i.1 + 1, by have := i.2; omega⟩ - f ⟨i.1, by have := i.2; omega⟩ else 0)) =
        f ⟨k + 1, hk⟩ - f ⟨k, by omega⟩ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ik]
      · simp [ik]
      · intro b _ hne
        have hbn : b.1 ≠ k := fun h ↦ hne (Fin.ext h)
        by_cases hbk : b.1 < k <;> simp [hbk, show b.1 < k + 1 ↔ b.1 < k by omega]
      · intro h; exact absurd (Finset.mem_univ ik) h
    linarith

private theorem muWavInterp_prefix_decomp {L : ℕ} (hL : 0 < L) (tabVal tabMu : Fin L → ℝ)
    (hmono : StrictMono tabVal) (k : ℕ) (hk : k < L) {m : ℝ}
    (hm1 : tabVal ⟨k, hk⟩ ≤ m) (hm2 : ∀ hk' : k < L - 1, m ≤ tabVal ⟨k + 1, by omega⟩) :
    muWavInterp tabVal tabMu m = tabMu ⟨k, hk⟩ +
      if hk' : k < L - 1 then
        ((m - tabVal ⟨k, hk⟩) / (tabVal ⟨k + 1, by omega⟩ - tabVal ⟨k, hk⟩)) *
          (tabMu ⟨k + 1, by omega⟩ - tabMu ⟨k, hk⟩)
      else 0 := by
  simp only [muWavInterp, hL, ↓reduceDIte]
  have htel := sum_prefix_telescope hL tabMu k hk
  have hterm : ∀ i : Fin (L - 1),
      max 0 (min 1 ((m - tabVal ⟨i.1, by have := i.2; omega⟩) /
        (tabVal ⟨i.1 + 1, by have := i.2; omega⟩ - tabVal ⟨i.1, by have := i.2; omega⟩))) *
        (tabMu ⟨i.1 + 1, by have := i.2; omega⟩ - tabMu ⟨i.1, by have := i.2; omega⟩) =
      (if i.1 < k then
        tabMu ⟨i.1 + 1, by have := i.2; omega⟩ - tabMu ⟨i.1, by have := i.2; omega⟩ else 0) +
      (if hki : i.1 = k then
        ((m - tabVal ⟨k, hk⟩) / (tabVal ⟨k + 1, by have := i.2; omega⟩ - tabVal ⟨k, hk⟩)) *
          (tabMu ⟨k + 1, by have := i.2; omega⟩ - tabMu ⟨k, hk⟩) else 0) := by
    intro i; have hi := i.2
    have hab : tabVal ⟨i.1, by omega⟩ < tabVal ⟨i.1 + 1, by omega⟩ :=
      hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    by_cases hlt : i.1 < k
    · rw [segFrac_eq_one hab ((hmono.monotone (Fin.mk_le_mk.mpr hlt)).trans hm1), one_mul]
      simp [hlt, show i.1 ≠ k by omega]
    · by_cases heq : i.1 = k
      · subst heq; rw [segFrac_eq_ratio hab hm1 (hm2 hi)]; simp
      · have hle : m ≤ tabVal ⟨i.1, by omega⟩ :=
          (hm2 (by omega)).trans (hmono.monotone (Fin.mk_le_mk.mpr (by omega)))
        rw [segFrac_eq_zero hab hle, zero_mul]; simp [hlt, heq]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← add_assoc, htel]
  congr 1
  by_cases hk' : k < L - 1
  · rw [Finset.sum_eq_single (⟨k, hk'⟩ : Fin (L - 1))]
    · simp [hk']
    · intro b _ hne
      have hbn : b.1 ≠ k := fun h ↦ hne (Fin.ext h)
      simp [hbn]
    · intro h; exact absurd (Finset.mem_univ (⟨k, hk'⟩ : Fin (L - 1))) h
  · rw [Finset.sum_eq_zero]
    · simp [hk']
    · intro b _; have hb := b.2; simp [show b.1 ≠ k by omega]

/-- `muWavInterp` reproduces exact table entries at every strictly monotone grid point. -/
theorem muWavInterp_grid {L : ℕ} {tabVal tabMu : Fin L → ℝ} (hmono : StrictMono tabVal)
    (j : Fin L) : muWavInterp tabVal tabMu (tabVal j) = tabMu j := by
  have hL : 0 < L := Nat.pos_of_ne_zero (Fin.pos j).ne'
  have hd := muWavInterp_prefix_decomp hL tabVal tabMu hmono j.1 j.2 le_rfl
    (fun _ ↦ hmono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ _)))
  simp [hd]

/-- On `[tabVal i, tabVal (i + 1)]`, the repaired lookup `muWavInterp` equals the exact linear
interpolant between `(tabVal i, tabMu i)` and `(tabVal (i + 1), tabMu (i + 1))` (using adjacent
indices `i` and `i + 1` rather than literal Eq. (50)'s `[index - 1, index + 1]`). -/
theorem muWavInterp_on_segment {L : ℕ} {tabVal tabMu : Fin L → ℝ} (hmono : StrictMono tabVal)
    (i : Fin (L - 1)) {m : ℝ}
    (hm1 : tabVal ⟨i.1, by have := i.2; omega⟩ ≤ m)
    (hm2 : m ≤ tabVal ⟨i.1 + 1, by have := i.2; omega⟩) :
    muWavInterp tabVal tabMu m =
      ((tabVal ⟨i.1 + 1, by have := i.2; omega⟩ - m) * tabMu ⟨i.1, by have := i.2; omega⟩ +
        (m - tabVal ⟨i.1, by have := i.2; omega⟩) * tabMu ⟨i.1 + 1, by have := i.2; omega⟩) /
        (tabVal ⟨i.1 + 1, by have := i.2; omega⟩ - tabVal ⟨i.1, by have := i.2; omega⟩) := by
  have hi := i.2; have hL : 0 < L := by omega
  rw [muWavInterp_prefix_decomp hL tabVal tabMu hmono i.1 (by omega) hm1 (fun _ ↦ hm2)]
  split_ifs
  have hden : tabVal ⟨i.1 + 1, by omega⟩ - tabVal ⟨i.1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))).ne'
  field_simp [hden]; ring

/-- Positivity of `muWavInterp` whenever all table values `tabMu` are positive. -/
theorem muWavInterp_pos {L : ℕ} (hL : 0 < L) {tabVal tabMu : Fin L → ℝ}
    (hmono : StrictMono tabVal) (hpos : ∀ j, 0 < tabMu j) (m : ℝ) :
    0 < muWavInterp tabVal tabMu m := by
  by_cases hm0 : m ≤ tabVal ⟨0, hL⟩
  · have h0 : muWavInterp tabVal tabMu m = tabMu ⟨0, hL⟩ := by
      simp only [muWavInterp, hL, ↓reduceDIte]
      have hsum : ∑ i : Fin (L - 1),
          max 0 (min 1 ((m - tabVal ⟨i.1, by have := i.2; omega⟩) /
            (tabVal ⟨i.1 + 1, by have := i.2; omega⟩ - tabVal ⟨i.1, by have := i.2; omega⟩))) *
            (tabMu ⟨i.1 + 1, by have := i.2; omega⟩ - tabMu ⟨i.1, by have := i.2; omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_; have hi := i.2
        have hab : tabVal ⟨i.1, by omega⟩ < tabVal ⟨i.1 + 1, by omega⟩ :=
          hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
        rw [segFrac_eq_zero hab (hm0.trans (hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))),
          zero_mul]
      linarith
    rw [h0]; exact hpos _
  · push Not at hm0
    let S_idx : Finset (Fin L) := Finset.univ.filter (fun k ↦ tabVal k ≤ m)
    have hne : S_idx.Nonempty := ⟨⟨0, hL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0.le⟩⟩
    let i0 : Fin L := S_idx.max' hne
    have hi0_mem : tabVal i0 ≤ m := (Finset.mem_filter.mp (S_idx.max'_mem hne)).2
    by_cases hlast : i0.1 < L - 1
    · have hm_hi : m < tabVal ⟨i0.1 + 1, by omega⟩ := by
        by_contra hle; push Not at hle
        exact Nat.not_succ_le_self i0.1 (Fin.mk_le_mk.mp (S_idx.le_max'
          ⟨i0.1 + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)))
      rw [muWavInterp_on_segment hmono ⟨i0.1, hlast⟩ hi0_mem hm_hi.le]
      have hden : 0 < tabVal ⟨i0.1 + 1, by omega⟩ - tabVal ⟨i0.1, by omega⟩ :=
        sub_pos.mpr (hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i0.1)))
      exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hm_hi) (hpos _))
        (mul_nonneg (sub_nonneg.mpr hi0_mem) (hpos _).le)) hden
    · have hi0_eq : i0 = ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ :=
        Fin.ext (by have := i0.2; dsimp only; omega)
      have hd := muWavInterp_prefix_decomp hL tabVal tabMu hmono (L - 1)
        (Nat.sub_lt hL Nat.one_pos) (hi0_eq ▸ hi0_mem) (fun h ↦ absurd h (lt_irrefl _))
      rw [hd]; split_ifs with hlt
      · exact absurd hlt (lt_irrefl _)
      · rw [add_zero]; exact hpos _

/-- Strictly monotone `37`-entry sample abscissa table reflecting Eq. (49)'s `[DD]_{1 × 37}`
dimension; MATLAB's proprietary `CWTFT` empirical numbers are not printed in `RYM10.tex`. -/
noncomputable def defaultTabVal : Fin 37 → ℝ := fun i ↦ 1 + (i.1 : ℝ) / 8

theorem defaultTabVal_def : defaultTabVal = fun i : Fin 37 ↦ 1 + (i.1 : ℝ) / 8 := by rfl

@[simp]
theorem defaultTabVal_apply (i : Fin 37) : defaultTabVal i = 1 + (i.1 : ℝ) / 8 := by rfl

theorem defaultTabVal_strictMono : StrictMono defaultTabVal := fun i j hij ↦ by
  simp only [defaultTabVal_apply]
  have hlt : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- Positive `37`-entry sample `μ_wav` ordinate table reflecting Eq. (49)'s `[DD]_{1 × 37}`
dimension; MATLAB's proprietary `CWTFT` empirical numbers are not printed in `RYM10.tex`. -/
noncomputable def defaultTabMu : Fin 37 → ℝ := fun i ↦ 1 + (i.1 : ℝ) / 36

theorem defaultTabMu_def : defaultTabMu = fun i : Fin 37 ↦ 1 + (i.1 : ℝ) / 36 := by rfl

@[simp]
theorem defaultTabMu_apply (i : Fin 37) : defaultTabMu i = 1 + (i.1 : ℝ) / 36 := by rfl

theorem defaultTabMu_pos (i : Fin 37) : 0 < defaultTabMu i := by
  simp only [defaultTabMu_apply]; positivity

/-- Sample mean of a real discrete signal on `ZMod M` (Eq. (43) adapted to `M = 2N + 1`). -/
noncomputable def timeMean {M : ℕ} [NeZero M] (x : ZMod M → ℝ) : ℝ :=
  (∑ j : ZMod M, x j) / (M : ℝ)

theorem timeMean_def {M : ℕ} [NeZero M] (x : ZMod M → ℝ) :
    timeMean x = (∑ j : ZMod M, x j) / (M : ℝ) := by rfl

/-- Mean-centered wavelet time-domain reconstruction `(Sum_j / C - x̃) / μ_wav` on
`ZMod (2 * N + 1)` (repaired Eqs. (42), (44), (51): uses uniform `2 * N + 1` indexing matching
`Sum_j` rather than `1..2N`, and places mean subtraction outside the `k`-sum as in Eq. (42)
rather than inside `C * √s_k` as in Eqs. (44), (51)). -/
noncomputable def cwtReconstructZeroMean {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav : ℝ) (X0 : Fin N → ℂ)
    (j : ZMod (2 * N + 1)) : ℝ :=
  let base : ZMod (2 * N + 1) → ℝ := fun i ↦ cwtSum dω N m S ω (hermitianExpand X0) i / C
  (base j - timeMean base) / μ_wav

theorem cwtReconstructZeroMean_def {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav : ℝ) (X0 : Fin N → ℂ)
    (j : ZMod (2 * N + 1)) :
    cwtReconstructZeroMean dω m S ω C μ_wav X0 j =
      let base : ZMod (2 * N + 1) → ℝ := fun i ↦ cwtSum dω N m S ω (hermitianExpand X0) i / C
      (base j - timeMean base) / μ_wav := by rfl

/-- Time-domain reconstruction incorporating DC coefficient `dcVal` via the exact
`ZMod (2 * N + 1)` inverse-DFT DC weight `dcVal / (2 * N + 1)` (repaired Eqs. (42), (44), (51)
and `flowchart.png`, using `2 * N + 1` indexing and replacing `X⁰(ω₁) / N` so that
`(ZMod.dft x) 0 = dcVal`). -/
noncomputable def reconstructTimeWithDC {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav dcVal : ℝ) (X0 : Fin N → ℂ)
    (j : ZMod (2 * N + 1)) : ℝ :=
  cwtReconstructZeroMean dω m S ω C μ_wav X0 j + dcVal / (2 * (N : ℝ) + 1)

theorem reconstructTimeWithDC_def {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav dcVal : ℝ) (X0 : Fin N → ℂ)
    (j : ZMod (2 * N + 1)) :
    reconstructTimeWithDC dω m S ω C μ_wav dcVal X0 j =
      cwtReconstructZeroMean dω m S ω C μ_wav X0 j + dcVal / (2 * (N : ℝ) + 1) := by rfl

/-- DC update gain factor `κ * log₁₀(Δω / (2π)) * ln(s)` used in Eq. (30) (`κ = 2`) and
Eqs. (57)–(59) (`κ ∈ {2, 10, 430}`). -/
noncomputable def dcUpdateGain (κ dω s_n : ℝ) : ℝ :=
  κ * Real.logb 10 (dω / (2 * Real.pi)) * Real.log s_n

theorem dcUpdateGain_def (κ dω s_n : ℝ) :
    dcUpdateGain κ dω s_n = κ * Real.logb 10 (dω / (2 * Real.pi)) * Real.log s_n := by rfl

/-- First-iteration DC update rule matching literal Eq. (30) (`RYM10.tex:451–456`):
`X_rec^1(ω₀) = 2 * log₁₀(Δω / (2π)) * ln(S₁) * sign(Re{X¹(ω₂)} - Re{X¹(ω₁)}) *
(Re{X¹(ω₂)} - Re{X⁰(ω₂)})`. Unlike Eqs. (57)–(59) (`dcUpdateSigned`), this omits the additive
`Re{X^n(ω₀)} +` term and compares `Re{X¹(ω₂)}` against the initial spectrum `Re{X⁰(ω₂)}`. -/
noncomputable def dcUpdateEq30 (dω s₁ x1_1 x1_2 x0_2 : ℝ) : ℝ :=
  dcUpdateGain 2 dω s₁ * Real.sign (x1_2 - x1_1) * (x1_2 - x0_2)

theorem dcUpdateEq30_def (dω s₁ x1_1 x1_2 x0_2 : ℝ) :
    dcUpdateEq30 dω s₁ x1_1 x1_2 x0_2 =
      dcUpdateGain 2 dω s₁ * Real.sign (x1_2 - x1_1) * (x1_2 - x0_2) := by rfl

/-- Signed iterative DC update rule for `n ≥ 1` matching Eqs. (57)–(59)
(`RYM10.tex:712–749`):
`Re{X^n(ω₀)} + κ * log₁₀(Δω / (2π)) * ln(s_n) * sign(Re{X^n(ω₂)} - Re{X^n(ω₁)}) *
(Re{X^{n+1}(ω₂)} - Re{X^n(ω₂)})`. Distinct from literal Eq. (30) (`dcUpdateEq30`), which lacks
the additive `Re{X^n(ω₀)} +` term and takes `(Re{X¹(ω₂)} - Re{X⁰(ω₂)})`. -/
noncomputable def dcUpdateSigned (κ dω s_n c_n x1_n x2_n x2_next : ℝ) : ℝ :=
  c_n + dcUpdateGain κ dω s_n * Real.sign (x2_n - x1_n) * (x2_next - x2_n)

theorem dcUpdateSigned_def (κ dω s_n c_n x1_n x2_n x2_next : ℝ) :
    dcUpdateSigned κ dω s_n c_n x1_n x2_n x2_next =
      c_n + dcUpdateGain κ dω s_n * Real.sign (x2_n - x1_n) * (x2_next - x2_n) := by rfl

/-- Clamped Hermitian spectrum keeping all non-DC bins equal to `X0` and setting DC bin `0`
to `c` (Step 4 of Section 6 and `flowchart.png`). -/
def clampedSpectrum {N : ℕ} (X0 : Fin N → ℂ) (c : ℝ) : ZMod (2 * N + 1) → ℂ :=
  hermitianExpandWithDC c X0

theorem clampedSpectrum_def {N : ℕ} (X0 : Fin N → ℂ) (c : ℝ) :
    clampedSpectrum X0 c = hermitianExpandWithDC c X0 := by rfl

/-- Full single iteration matching `flowchart.png`: from current DC value `c_n` and original
one-sided spectrum `X0`, reconstruct `x_rec^{n+1}`, apply `ZMod.dft` to form `X_rec^{n+1}`,
and return `(x_rec^{n+1}, X_rec^{n+1}, c_{n+1}, clampedSpectrum X0 c_{n+1})`. -/
noncomputable def reconstructStep {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav : ℝ) (X0 : Fin N → ℂ)
    (dcUpdate : (ZMod (2 * N + 1) → ℂ) → ℝ → ℝ) (c_n : ℝ) :
    (ZMod (2 * N + 1) → ℝ) × (ZMod (2 * N + 1) → ℂ) × ℝ × (ZMod (2 * N + 1) → ℂ) :=
  let xNext := reconstructTimeWithDC dω m S ω C μ_wav c_n X0
  let XNext := ZMod.dft (fun j ↦ (xNext j : ℂ))
  let cNext := dcUpdate XNext c_n
  (xNext, XNext, cNext, clampedSpectrum X0 cNext)

theorem reconstructStep_def {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav : ℝ) (X0 : Fin N → ℂ)
    (dcUpdate : (ZMod (2 * N + 1) → ℂ) → ℝ → ℝ) (c_n : ℝ) :
    reconstructStep dω m S ω C μ_wav X0 dcUpdate c_n =
      let xNext := reconstructTimeWithDC dω m S ω C μ_wav c_n X0
      let XNext := ZMod.dft (fun j ↦ (xNext j : ℂ))
      let cNext := dcUpdate XNext c_n
      (xNext, XNext, cNext, clampedSpectrum X0 cNext) := by rfl

/-- The clamped output spectrum of `reconstructStep` always has a strictly real-valued inverse
DFT, ready for the next iteration. -/
theorem reconstructStep_clamped_invDFT_im_eq_zero {n_s N : ℕ} (dω : ℝ) (m : ℕ)
    (S : Fin n_s → ℝ) (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav : ℝ) (X0 : Fin N → ℂ)
    (dcUpdate : (ZMod (2 * N + 1) → ℂ) → ℝ → ℝ) (c_n : ℝ) (k : ZMod (2 * N + 1)) :
    (ZMod.dft.symm (reconstructStep dω m S ω C μ_wav X0 dcUpdate c_n).2.2.2 k).im = 0 :=
  invDFT_hermitianExpandWithDC_im_eq_zero _ X0 k

/-! ### 4. Actual Iterative Algorithm (`paperAlgo*`) and Stabilization (Eqs. (30), (57)–(59)) -/

/-- Exact time-domain step difference induced by two DC iterates `c₁, c₂`. -/
theorem reconstructTimeWithDC_sub_eq {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav : ℝ) (X0 : Fin N → ℂ)
    (c₁ c₂ : ℝ) (j : ZMod (2 * N + 1)) :
    reconstructTimeWithDC dω m S ω C μ_wav c₁ X0 j -
      reconstructTimeWithDC dω m S ω C μ_wav c₂ X0 j =
      (c₁ - c₂) / (2 * (N : ℝ) + 1) := by
  simp only [reconstructTimeWithDC_def]; ring

private theorem dft_const_ne_zero {M : ℕ} [NeZero M] (c : ℂ) {k : ZMod M} (hk : k ≠ 0) :
    ZMod.dft (fun _ : ZMod M ↦ c) k = 0 := by
  rw [ZMod.dft_apply]
  have hprim : ZMod.stdAddChar.mulShift (-k) ≠ 1 :=
    ZMod.isPrimitive_stdAddChar M (neg_ne_zero.mpr hk)
  have hsum : ∑ j : ZMod M, ZMod.stdAddChar (-(j * k)) = 0 := by
    have hre : (∑ j : ZMod M, ZMod.stdAddChar (-(j * k))) =
        ∑ j : ZMod M, (ZMod.stdAddChar.mulShift (-k)) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [AddChar.mulShift_apply, neg_mul, mul_comm k j]
    rw [hre]
    exact AddChar.sum_eq_zero_of_ne_one hprim
  simp only [smul_eq_mul, ← Finset.sum_mul, hsum, zero_mul]

/-- The zero-mean wavelet reconstruction component sums to `0` over `ZMod (2 * N + 1)`. -/
theorem sum_cwtReconstructZeroMean {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav : ℝ) (X0 : Fin N → ℂ) :
    ∑ j : ZMod (2 * N + 1), cwtReconstructZeroMean dω m S ω C μ_wav X0 j = 0 := by
  let base : ZMod (2 * N + 1) → ℝ := fun i ↦ cwtSum dω N m S ω (hermitianExpand X0) i / C
  have hcard : (Fintype.card (ZMod (2 * N + 1)) : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [ZMod.card]; push_cast; ring
  have hden : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  simp only [cwtReconstructZeroMean, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard, timeMean]
  rw [show ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 by push_cast; ring,
    div_right_comm _ C (2 * (N : ℝ) + 1), mul_div_cancel_left₀ _ hden, sub_self, zero_div]

/-- Exact DFT DC bin of `reconstructTimeWithDC`: `(ZMod.dft xNext) 0 = (dcVal : ℂ)`. -/
theorem dft_reconstructTimeWithDC_zero {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav dcVal : ℝ) (X0 : Fin N → ℂ) :
    ZMod.dft (fun j ↦ (reconstructTimeWithDC dω m S ω C μ_wav dcVal X0 j : ℂ)) 0 =
      (dcVal : ℂ) := by
  rw [ZMod.dft_apply_zero]
  have hsum : (∑ j : ZMod (2 * N + 1),
      (reconstructTimeWithDC dω m S ω C μ_wav dcVal X0 j : ℂ)) =
      (((∑ j : ZMod (2 * N + 1),
        (cwtReconstructZeroMean dω m S ω C μ_wav X0 j + dcVal / (2 * (N : ℝ) + 1))) : ℝ) : ℂ) := by
    simp only [reconstructTimeWithDC_def]; push_cast; rfl
  rw [hsum, Finset.sum_add_distrib, sum_cwtReconstructZeroMean, zero_add, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hden : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  rw [show ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 by push_cast; ring, mul_div_cancel₀ _ hden]

/-- Non-DC DFT bins (`k ≠ 0`) of `reconstructTimeWithDC` are independent of `dcVal`. -/
theorem dft_reconstructTimeWithDC_ne_zero {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav dcVal : ℝ) (X0 : Fin N → ℂ)
    {k : ZMod (2 * N + 1)} (hk : k ≠ 0) :
    ZMod.dft (fun j ↦ (reconstructTimeWithDC dω m S ω C μ_wav dcVal X0 j : ℂ)) k =
      ZMod.dft (fun j ↦ (cwtReconstructZeroMean dω m S ω C μ_wav X0 j : ℂ)) k := by
  have hadd : (fun j : ZMod (2 * N + 1) ↦
      (reconstructTimeWithDC dω m S ω C μ_wav dcVal X0 j : ℂ)) =
      (fun j ↦ (cwtReconstructZeroMean dω m S ω C μ_wav X0 j : ℂ)) +
      (fun _ ↦ ((dcVal / (2 * (N : ℝ) + 1) : ℝ) : ℂ)) := by
    ext j; simp [reconstructTimeWithDC_def]
  rw [hadd, map_add, Pi.add_apply, dft_const_ne_zero _ hk, add_zero]

/-- One-step stabilization of the iterative signed update rule `dcUpdateSigned` from
Eqs. (57)–(59) (`RYM10.tex:712–749`) — distinct from Eq. (30)'s `0 → 1` rule `dcUpdateEq30`,
which lacks `Re{X^n(ω_0)} +` and compares against `Re{X⁰(ω_2)}`. Because `reconstructTimeWithDC`
shifts `cwtReconstructZeroMean` by a constant in `j`, for `N ≥ 1` (`2 ≠ 0` in `ZMod (2 * N + 1)`)
the DFT bin `2` of `reconstructTimeWithDC` is independent of `dcVal`, so `dcUpdateSigned`
produces zero increment for all `n ≥ 1`. -/
theorem dcUpdateSigned_reconstructStep_stabilizes {n_s N : ℕ} (hN : 1 ≤ N)
    (dω s_n : ℝ) (m : ℕ) (S : Fin n_s → ℝ) (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ)
    (X0 : Fin N → ℂ) (cPrev cCurr : ℝ) :
    let XPrev := ZMod.dft (fun j ↦ (reconstructTimeWithDC dω m S ω C μ_wav cPrev X0 j : ℂ))
    let XCurr := ZMod.dft (fun j ↦ (reconstructTimeWithDC dω m S ω C μ_wav cCurr X0 j : ℂ))
    dcUpdateSigned κ dω s_n cCurr (XPrev 1).re (XPrev 2).re (XCurr 2).re = cCurr := by
  have h2ne : (2 : ZMod (2 * N + 1)) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    have hlt : 2 < 2 * N + 1 := by omega
    rw [show (2 : ZMod (2 * N + 1)) = ((2 : ℕ) : ZMod (2 * N + 1)) from rfl,
      ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega
  simp only [dcUpdateSigned]
  rw [dft_reconstructTimeWithDC_ne_zero dω m S ω C μ_wav cPrev X0 h2ne,
    dft_reconstructTimeWithDC_ne_zero dω m S ω C μ_wav cCurr X0 h2ne]
  simp

/-- Simulation gain choices `κ = 2`, `κ = 10`, and `κ = 430` from Eqs. (57)–(59). -/
theorem dcUpdateSigned_simulation_gains (dω s_n c_n x1_n x2_n x2_next : ℝ) :
    dcUpdateSigned 2 dω s_n c_n x1_n x2_n x2_next =
      c_n + (2 * Real.logb 10 (dω / (2 * Real.pi)) * Real.log s_n) *
        Real.sign (x2_n - x1_n) * (x2_next - x2_n) ∧
    dcUpdateSigned 10 dω s_n c_n x1_n x2_n x2_next =
      c_n + (10 * Real.logb 10 (dω / (2 * Real.pi)) * Real.log s_n) *
        Real.sign (x2_n - x1_n) * (x2_next - x2_n) ∧
    dcUpdateSigned 430 dω s_n c_n x1_n x2_n x2_next =
      c_n + (430 * Real.logb 10 (dω / (2 * Real.pi)) * Real.log s_n) *
        Real.sign (x2_n - x1_n) * (x2_next - x2_n) :=
  ⟨rfl, rfl, rfl⟩

/-- Iterative DC sequence generated by the paper's actual algorithm: starting from `c₀ = 0`
(Eq. (21)), applying `dcUpdateEq30` (Eq. (30), `RYM10.tex:451–456`) at step `0 → 1`, and
applying `dcUpdateSigned` (Eqs. (57)–(59), `RYM10.tex:712–749`) for `n ≥ 1`. -/
noncomputable def paperAlgoDC {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ) : ℕ → ℝ
  | 0 => 0
  | 1 =>
    let x0 := reconstructTimeWithDC dω m S ω C μ_wav 0 X0
    let X1 := ZMod.dft (fun j ↦ (x0 j : ℂ))
    dcUpdateEq30 dω (sSeq 0) (X1 1).re (X1 2).re (hermitianExpand X0 2).re
  | n + 2 =>
    let cPrev := paperAlgoDC dω m S ω C μ_wav κ sSeq X0 n
    let cCurr := paperAlgoDC dω m S ω C μ_wav κ sSeq X0 (n + 1)
    let XPrev := ZMod.dft (fun j ↦ (reconstructTimeWithDC dω m S ω C μ_wav cPrev X0 j : ℂ))
    let XCurr := ZMod.dft (fun j ↦ (reconstructTimeWithDC dω m S ω C μ_wav cCurr X0 j : ℂ))
    dcUpdateSigned κ dω (sSeq (n + 1)) cCurr (XPrev 1).re (XPrev 2).re (XCurr 2).re

@[simp]
theorem paperAlgoDC_zero {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ) :
    paperAlgoDC dω m S ω C μ_wav κ sSeq X0 0 = 0 := by rfl

theorem paperAlgoDC_one {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ) :
    paperAlgoDC dω m S ω C μ_wav κ sSeq X0 1 =
      let x0 := reconstructTimeWithDC dω m S ω C μ_wav 0 X0
      let X1 := ZMod.dft (fun j ↦ (x0 j : ℂ))
      dcUpdateEq30 dω (sSeq 0) (X1 1).re (X1 2).re (hermitianExpand X0 2).re := by rfl

theorem paperAlgoDC_add_two {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ) (n : ℕ) :
    paperAlgoDC dω m S ω C μ_wav κ sSeq X0 (n + 2) =
      let cPrev := paperAlgoDC dω m S ω C μ_wav κ sSeq X0 n
      let cCurr := paperAlgoDC dω m S ω C μ_wav κ sSeq X0 (n + 1)
      let XPrev := ZMod.dft (fun j ↦ (reconstructTimeWithDC dω m S ω C μ_wav cPrev X0 j : ℂ))
      let XCurr := ZMod.dft (fun j ↦ (reconstructTimeWithDC dω m S ω C μ_wav cCurr X0 j : ℂ))
      dcUpdateSigned κ dω (sSeq (n + 1)) cCurr (XPrev 1).re (XPrev 2).re (XCurr 2).re := by
  rfl

/-- Time-domain iterate sequence `x_rec^n` generated by `paperAlgoDC`. -/
noncomputable def paperAlgoTime {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ)
    (n : ℕ) (j : ZMod (2 * N + 1)) : ℝ :=
  reconstructTimeWithDC dω m S ω C μ_wav (paperAlgoDC dω m S ω C μ_wav κ sSeq X0 n) X0 j

theorem paperAlgoTime_def {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ)
    (n : ℕ) (j : ZMod (2 * N + 1)) :
    paperAlgoTime dω m S ω C μ_wav κ sSeq X0 n j =
      reconstructTimeWithDC dω m S ω C μ_wav
        (paperAlgoDC dω m S ω C μ_wav κ sSeq X0 n) X0 j := by rfl

/-- Discrete Fourier transform `X_rec^n` of the time-domain iterate `paperAlgoTime`. -/
noncomputable def paperAlgoDFT {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ)
    (n : ℕ) : ZMod (2 * N + 1) → ℂ :=
  ZMod.dft (fun j ↦ (paperAlgoTime dω m S ω C μ_wav κ sSeq X0 n j : ℂ))

theorem paperAlgoDFT_def {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ)
    (n : ℕ) :
    paperAlgoDFT dω m S ω C μ_wav κ sSeq X0 n =
      ZMod.dft (fun j ↦ (paperAlgoTime dω m S ω C μ_wav κ sSeq X0 n j : ℂ)) := by rfl

@[simp]
theorem paperAlgoDFT_zero_bin {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ)
    (n : ℕ) :
    paperAlgoDFT dω m S ω C μ_wav κ sSeq X0 n 0 =
      (paperAlgoDC dω m S ω C μ_wav κ sSeq X0 n : ℂ) :=
  dft_reconstructTimeWithDC_zero dω m S ω C μ_wav _ X0

/-- Clamped Hermitian spectrum `\hat{X}_rec^n` produced by `paperAlgoDC`. -/
noncomputable def paperAlgoClamped {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ)
    (n : ℕ) : ZMod (2 * N + 1) → ℂ :=
  clampedSpectrum X0 (paperAlgoDC dω m S ω C μ_wav κ sSeq X0 n)

theorem paperAlgoClamped_def {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ)
    (n : ℕ) :
    paperAlgoClamped dω m S ω C μ_wav κ sSeq X0 n =
      clampedSpectrum X0 (paperAlgoDC dω m S ω C μ_wav κ sSeq X0 n) := by rfl

/-- Exact non-DC stability of `paperAlgoClamped`: at every iteration `n`, all non-DC bins
(`j ≠ 0`) agree identically with `hermitianExpand X0`. -/
theorem paperAlgoClamped_nonDC {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ)
    (n : ℕ) {j : ZMod (2 * N + 1)} (hj : j ≠ 0) :
    paperAlgoClamped dω m S ω C μ_wav κ sSeq X0 n j = hermitianExpand X0 j := by
  have hj_val : j.val ≠ 0 := fun h ↦ hj (ZMod.val_injective (2 * N + 1) (by simpa using h))
  simp [paperAlgoClamped_def, clampedSpectrum_def, hermitianExpand_def,
    hermitianExpandWithDC_def, hj_val]

/-- The inverse DFT of `paperAlgoClamped` is strictly real-valued at every iteration `n`. -/
theorem paperAlgoClamped_invDFT_im_eq_zero {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ)
    (n : ℕ) (k : ZMod (2 * N + 1)) :
    (ZMod.dft.symm (paperAlgoClamped dω m S ω C μ_wav κ sSeq X0 n) k).im = 0 :=
  invDFT_hermitianExpandWithDC_im_eq_zero _ X0 k

/-- At iteration `0 → 1`, `reconstructStep` (`flowchart.png`) with `dcUpdateEq30` produces
`paperAlgoTime 0`, `paperAlgoDFT 0`, `paperAlgoDC 1`, and `paperAlgoClamped 1`. -/
theorem paperAlgo_eq_reconstructStep_zero {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ) :
    reconstructStep dω m S ω C μ_wav X0
        (fun XNext _ ↦
          dcUpdateEq30 dω (sSeq 0) (XNext 1).re (XNext 2).re (hermitianExpand X0 2).re)
        (paperAlgoDC dω m S ω C μ_wav κ sSeq X0 0) =
      (paperAlgoTime dω m S ω C μ_wav κ sSeq X0 0,
       paperAlgoDFT dω m S ω C μ_wav κ sSeq X0 0,
       paperAlgoDC dω m S ω C μ_wav κ sSeq X0 1,
       paperAlgoClamped dω m S ω C μ_wav κ sSeq X0 1) := by
  simp only [reconstructStep_def, paperAlgoDFT_def, paperAlgoClamped_def, paperAlgoDC_zero,
    paperAlgoDC_one, paperAlgoTime]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  dsimp only
  rw [paperAlgoTime_def, paperAlgoDC_zero]

/-- For every iteration `n ≥ 1`, `reconstructStep` (`flowchart.png`) with `dcUpdateSigned`
produces `paperAlgoTime (n + 1)`, `paperAlgoDFT (n + 1)`, `paperAlgoDC (n + 2)`, and
`paperAlgoClamped (n + 2)`. -/
theorem paperAlgo_eq_reconstructStep {n_s N : ℕ} (dω : ℝ) (m : ℕ) (S : Fin n_s → ℝ)
    (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ) (X0 : Fin N → ℂ) (n : ℕ) :
    reconstructStep dω m S ω C μ_wav X0
        (fun XNext cCurr ↦
          let XPrev := paperAlgoDFT dω m S ω C μ_wav κ sSeq X0 n
          dcUpdateSigned κ dω (sSeq (n + 1)) cCurr (XPrev 1).re (XPrev 2).re (XNext 2).re)
        (paperAlgoDC dω m S ω C μ_wav κ sSeq X0 (n + 1)) =
      (paperAlgoTime dω m S ω C μ_wav κ sSeq X0 (n + 1),
       paperAlgoDFT dω m S ω C μ_wav κ sSeq X0 (n + 1),
       paperAlgoDC dω m S ω C μ_wav κ sSeq X0 (n + 2),
       paperAlgoClamped dω m S ω C μ_wav κ sSeq X0 (n + 2)) := by
  simp only [reconstructStep_def, paperAlgoDFT_def, paperAlgoClamped_def, paperAlgoDC_add_two,
    paperAlgoTime]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  dsimp only
  rw [paperAlgoTime_def]

/-- Stabilization of `paperAlgoDC` after one iteration: for `1 ≤ N`, `c_{n+1} = c₁` for all
`n ≥ 1`. -/
theorem paperAlgoDC_stabilizes_from_one {n_s N : ℕ} (hN : 1 ≤ N) (dω : ℝ) (m : ℕ)
    (S : Fin n_s → ℝ) (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ)
    (X0 : Fin N → ℂ) :
    ∀ n ≥ 1,
      paperAlgoDC dω m S ω C μ_wav κ sSeq X0 (n + 1) =
        paperAlgoDC dω m S ω C μ_wav κ sSeq X0 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [paperAlgoDC_add_two]
    exact dcUpdateSigned_reconstructStep_stabilizes hN dω (sSeq 1) m S ω C μ_wav κ X0 _ _
  | succ k hk ih =>
    calc paperAlgoDC dω m S ω C μ_wav κ sSeq X0 (k + 1 + 1)
        = paperAlgoDC dω m S ω C μ_wav κ sSeq X0 (k + 1) := by
          rw [paperAlgoDC_add_two]
          exact dcUpdateSigned_reconstructStep_stabilizes hN dω (sSeq (k + 1)) m S ω C μ_wav κ
            X0 _ _
      _ = paperAlgoDC dω m S ω C μ_wav κ sSeq X0 1 := ih

/-- Stabilization of the reconstructed time-domain iterates `paperAlgoTime` after one iteration:
for `1 ≤ N` and every `n ≥ 1`, `|x_rec^{n+1}(j) - x_rec^n(j)| = 0` at every grid index `j`. -/
theorem paperAlgo_stabilizes_from_one {n_s N : ℕ} (hN : 1 ≤ N) (dω : ℝ) (m : ℕ)
    (S : Fin n_s → ℝ) (ω : ZMod (2 * N + 1) → ℝ) (C μ_wav κ : ℝ) (sSeq : ℕ → ℝ)
    (X0 : Fin N → ℂ) :
    ∀ n ≥ 1, ∀ j : ZMod (2 * N + 1),
      |paperAlgoTime dω m S ω C μ_wav κ sSeq X0 (n + 1) j -
        paperAlgoTime dω m S ω C μ_wav κ sSeq X0 n j| = 0 := by
  intro n hn j
  have h1 : paperAlgoDC dω m S ω C μ_wav κ sSeq X0 (n + 1) =
      paperAlgoDC dω m S ω C μ_wav κ sSeq X0 1 :=
    paperAlgoDC_stabilizes_from_one hN dω m S ω C μ_wav κ sSeq X0 n hn
  have h2 : paperAlgoDC dω m S ω C μ_wav κ sSeq X0 n =
      paperAlgoDC dω m S ω C μ_wav κ sSeq X0 1 := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · rfl
    · rw [show n = (n - 1) + 1 by omega]
      exact paperAlgoDC_stabilizes_from_one hN dω m S ω C μ_wav κ sSeq X0 (n - 1) (by omega)
  simp only [paperAlgoTime_def, h1, h2, sub_self, abs_zero]

/-- End-to-end non-vacuous instantiation of the paper's discrete algorithm combining
`scaleCoverage_example_18`, `discreteAdmissibility_pos`, `defaultTabVal` / `defaultTabMu`
(`37`-entry sample tables), `muWavInterp_pos`, `paperAlgoClamped_nonDC`,
`paperAlgoClamped_invDFT_im_eq_zero`, and `paperAlgo_stabilizes_from_one`. -/
theorem discreteAlgo_end_to_end_witness (X0 : Fin 1000 → ℂ) (κ : ℝ) :
    let S : Fin 18 → ℝ := fun k ↦ scaleAt defaultFirstScale defaultScaleStep k.1
    let ω : ZMod (2 * 1000 + 1) → ℝ := fun j ↦ freqGrid (1 / 10) j.val
    let C : ℝ := discreteAdmissibility (1 / 10) 1000 4 S ω
    let μ_wav : ℝ := muWavInterp defaultTabVal defaultTabMu 4
    let sSeq : ℕ → ℝ := fun k ↦ scaleAt defaultFirstScale defaultScaleStep k
    0 < C ∧ 0 < μ_wav ∧
      (∀ k : Fin 18, S k ≤ (1000 : ℝ) / 100) ∧
      (∀ (n : ℕ) (j : ZMod (2 * 1000 + 1)), j ≠ 0 →
        paperAlgoClamped (1 / 10) 4 S ω C μ_wav κ sSeq X0 n j = hermitianExpand X0 j) ∧
      (∀ (n : ℕ) (k : ZMod (2 * 1000 + 1)),
        (ZMod.dft.symm (paperAlgoClamped (1 / 10) 4 S ω C μ_wav κ sSeq X0 n) k).im = 0) ∧
      (∀ n ≥ 1,
        paperAlgoDC (1 / 10) 4 S ω C μ_wav κ sSeq X0 (n + 1) =
          paperAlgoDC (1 / 10) 4 S ω C μ_wav κ sSeq X0 1 ∧
        ∀ j : ZMod (2 * 1000 + 1),
          |paperAlgoTime (1 / 10) 4 S ω C μ_wav κ sSeq X0 (n + 1) j -
            paperAlgoTime (1 / 10) 4 S ω C μ_wav κ sSeq X0 n j| = 0) := by
  intro S ω C μ_wav sSeq
  have hdω : (0 : ℝ) < 1 / 10 := by norm_num
  have hs1 : (0 : ℝ) < defaultFirstScale := by simp [defaultFirstScale]
  have hds : (0 : ℝ) < defaultScaleStep := by simp [defaultScaleStep]
  have hC : 0 < C := discreteAdmissibility_pos (by omega) (by omega) (by omega) hdω
    (fun k ↦ scaleAt_pos hs1 defaultScaleStep k.1)
    (fun j hj1 _ ↦ freqGrid_pos hdω hj1)
  have hmu : 0 < μ_wav := muWavInterp_pos (by omega) defaultTabVal_strictMono defaultTabMu_pos 4
  have hcov : ∀ k : Fin 18, S k ≤ (1000 : ℝ) / 100 := fun k ↦ by
    have hk_le : scaleAt defaultFirstScale defaultScaleStep k.1 ≤
        scaleAt defaultFirstScale defaultScaleStep 18 :=
      (scaleAt_strictMono hs1 hds).monotone (Nat.le_of_lt k.2)
    exact hk_le.trans scaleCoverage_example_18.1
  refine ⟨hC, hmu, hcov, fun n _ hj ↦ paperAlgoClamped_nonDC _ 4 S ω C μ_wav κ sSeq X0 n hj,
    fun n k ↦ paperAlgoClamped_invDFT_im_eq_zero _ 4 S ω C μ_wav κ sSeq X0 n k, fun n hn ↦
    ⟨paperAlgoDC_stabilizes_from_one (by omega) _ 4 S ω C μ_wav κ sSeq X0 n hn,
      paperAlgo_stabilizes_from_one (by omega) _ 4 S ω C μ_wav κ sSeq X0 n hn⟩⟩

end Papers.arxiv_2412_09633
