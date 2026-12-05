module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio Dalossa Freire, Isabel Gebauer
   Soares, "Conservation of the passband signal amplitude using a filter based on the Fast
   Fourier Transform algorithm", arXiv:2407.13414, https://arxiv.org/abs/2407.13414. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Frequency Grid, Cutoff Bin Selection, and Shifted-Symmetric Spectral Masks

This module formalizes the discrete frequency grid, cutoff bin selection, shifted-symmetric
spectral masks, DC-preserving and single-frequency masks, naive unshifted masks, and the
1-based R / MATLAB indexing translation for the FFT-based passband filter of Freire and Soares
(`arXiv:2407.13414`).

## Main definitions

* `freqGrid`: discrete frequency grid `(fs / N) * k` for `N` samples at sampling rate `fs`.
* `upperCutoffIdx`, `lowerCutoffIdx`: largest bin below `fHigh` and smallest bin above `fLow`.
* `pointFreqIdx`: unique bin matching a target frequency `fPt`, if present.
* `shiftedIntervalMaskNat`, `shiftedIntervalMask`: shifted-symmetric band-pass mask on `ℕ` and
  `ZMod N` preserving conjugate bin pairs `(k, N - k)` while zeroing DC when `0 < k₂`.
* `lowPassMask`, `highPassMask`, `bandStopMask`: shifted-symmetric low-pass, high-pass, and
  band-stop masks on `ZMod N`.
* `dcPreservingShiftedMask`: variant of `shiftedIntervalMask` preserving the DC bin `0`.
* `pointFreqMaskNat`, `pointFreqMask`: single-frequency mask keeping a bin `i₀` and its conjugate.
* `unshiftedIntervalMaskNat`, `unshiftedIntervalMask`: naive unshifted mask whose boundary
  indexing breaks conjugate symmetry on `ZMod N`.
* `pythonShiftedZeroed`, `pythonShiftedMask`: 0-based Python half-open slice zeroing rule and mask.
* `rMatlabShiftedZeroed1Based`, `rMatlabShiftedMask`: 1-based MATLAB monotone slice zeroing rule
  and mask.
* `rSeq`, `rExactShiftedZeroed1Based`, `rExactShiftedMask`: exact model of R's bidirectional `:`
  sequence operator and resulting mask.

## Source correspondence

Formalizes the four frequency-interval filter types, frequency grid, cutoff bin selection,
shifted-symmetric vs. unshifted interval masks, DC preservation, point-frequency masks, and
Python / R / MATLAB implementations from Sections 2, 3, 4, and 5 of
`main.tex`.

## Formalization Notes

* In the R implementation (`filter_IF` with `shift_sim = TRUE`), the upper stopband slice
  `(N - index2 + 3):N` evaluates to `(N + 1):N = c(N + 1, N)` when `index2 = 2` (fundamental
  frequency bin `k₂ = 1`), writing out of bounds at `N + 1` and zeroing bin `N` (conjugate of
  bin `2`) while keeping bin `2` (`erratum_rMatlab_fundamental_bin_asymmetry`).
* Similarly, when `index2 = 1` (DC-inclusive lower cutoff `k₂ = 0`), R's lower slice
  `1:(index2 - 1) = 1:0 = c(1, 0)` zeroes the DC bin `1` (`k = 0`) and `(N - index2 + 3):N`
  evaluates to `(N + 2):N`, zeroing bin `N` (`erratum_r_dc_bin_zeroed`).
* Moreover, when `N < 2 * k₁ + 2` (e.g. `N = 8, k₁ = 4`, so `r₁ = 5`), the middle stopband slice
  `(index1 + 1):(N - index1 + 1)` evaluates in R to `6:4 = c(6, 5, 4)`, zeroing passband bins
  (`erratum_r_upper_cutoff_inversion`).
-/

@[expose] public section

namespace Papers.arxiv_2407_13414

/-! ### Frequency grid and cutoff bin selection -/

/-- Discrete frequency grid `freqGrid N fs k = (fs / N) * k` (in Hz) for `N` samples and sampling
frequency `fs`. -/
noncomputable def freqGrid (N : ℕ) (fs : ℝ) (k : ℕ) : ℝ :=
  (fs / (N : ℝ)) * (k : ℝ)

/-- Definitional unfolding for `freqGrid`. -/
theorem freqGrid_def (N : ℕ) (fs : ℝ) (k : ℕ) :
    freqGrid N fs k = (fs / (N : ℝ)) * (k : ℝ) :=
  rfl

/-- Simp normal form for `freqGrid`. -/
@[simp, grind =]
theorem freqGrid_apply (N : ℕ) (fs : ℝ) (k : ℕ) :
    freqGrid N fs k = (fs / (N : ℝ)) * (k : ℝ) :=
  rfl

/-- The DC bin `k = 0` has frequency `0`. -/
theorem freqGrid_zero (N : ℕ) (fs : ℝ) : freqGrid N fs 0 = 0 := by
  simp

/-- For positive sample count `N` and positive sampling frequency `fs`, `freqGrid N fs` is
strictly increasing. -/
theorem strictMono_freqGrid {N : ℕ} {fs : ℝ} (hN : 0 < N) (hfs : 0 < fs) :
    StrictMono (freqGrid N fs) := by
  intro a b hab
  have hstep : 0 < fs / (N : ℝ) := div_pos hfs (Nat.cast_pos.mpr hN)
  simpa [freqGrid_apply] using mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) hstep

/-- Adjacent grid bins are separated by the frequency resolution `fs / N` when `0 < N`. -/
theorem freqGrid_sub_succ {N : ℕ} (hN : 0 < N) (fs : ℝ) (k : ℕ) :
    freqGrid N fs (k + 1) - freqGrid N fs k = fs / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [freqGrid_apply]
  push_cast
  field_simp
  ring

/-- Largest bin index `k < N` satisfying `freqGrid N fs k ≤ fHigh`, defaulting to `0` if none. -/
noncomputable def upperCutoffIdx (N : ℕ) (fs fHigh : ℝ) : ℕ := by
  classical
  exact ((Finset.range N).filter fun k => freqGrid N fs k ≤ fHigh).sup id

/-- Definitional characterization of `upperCutoffIdx`. -/
theorem upperCutoffIdx_def (N : ℕ) (fs fHigh : ℝ) :
    upperCutoffIdx N fs fHigh =
      by classical exact ((Finset.range N).filter fun k => freqGrid N fs k ≤ fHigh).sup id :=
  rfl

/-- When `0 < N`, `upperCutoffIdx N fs fHigh` is strictly less than `N`. -/
theorem upperCutoffIdx_lt {N : ℕ} (hN : 0 < N) (fs fHigh : ℝ) :
    upperCutoffIdx N fs fHigh < N := by
  rw [upperCutoffIdx_def, Finset.sup_lt_iff hN]
  intro k hk
  exact Finset.mem_range.mp (Finset.mem_filter.mp hk).1

/-- When `0 < N`, `0 < fs`, and `0 ≤ fHigh`, the grid frequency at `upperCutoffIdx N fs fHigh` is
at most `fHigh`. -/
theorem freqGrid_upperCutoffIdx_le {N : ℕ} {fs fHigh : ℝ} (hN : 0 < N) (hfs : 0 < fs)
    (hfHigh : 0 ≤ fHigh) :
    freqGrid N fs (upperCutoffIdx N fs fHigh) ≤ fHigh := by
  rw [upperCutoffIdx_def]
  have h0 : 0 ∈ (Finset.range N).filter fun k => freqGrid N fs k ≤ fHigh :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, by convert hfHigh using 1; simp⟩
  obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨0, h0⟩ id
  have hle : freqGrid N fs k ≤ fHigh := by convert (Finset.mem_filter.mp hk).2
  have hmono :
      freqGrid N fs (((Finset.range N).filter fun k => freqGrid N fs k ≤ fHigh).sup id) ≤
        freqGrid N fs k :=
    (strictMono_freqGrid hN hfs).monotone (le_of_eq hsup)
  exact hmono.trans hle

/-- For `k < N`, `k ≤ upperCutoffIdx N fs fHigh` if and only if `freqGrid N fs k ≤ fHigh`
(assuming `0 < N`, `0 < fs`, and `0 ≤ fHigh`). -/
theorem le_upperCutoffIdx_iff {N : ℕ} {fs fHigh : ℝ} {k : ℕ} (hN : 0 < N) (hfs : 0 < fs)
    (hfHigh : 0 ≤ fHigh) (hk : k < N) :
    k ≤ upperCutoffIdx N fs fHigh ↔ freqGrid N fs k ≤ fHigh := by
  constructor
  · intro hle
    exact ((strictMono_freqGrid hN hfs).monotone hle).trans
      (freqGrid_upperCutoffIdx_le hN hfs hfHigh)
  · intro hfk
    rw [upperCutoffIdx_def]
    exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by convert hfk⟩)

/-- Smallest bin index `k < N` satisfying `fLow ≤ freqGrid N fs k`, defaulting to `0` if none. -/
noncomputable def lowerCutoffIdx (N : ℕ) (fs fLow : ℝ) : ℕ := by
  classical
  exact if h : ∃ k, k < N ∧ fLow ≤ freqGrid N fs k then Nat.find h else 0

/-- Definitional characterization of `lowerCutoffIdx`. -/
theorem lowerCutoffIdx_def (N : ℕ) (fs fLow : ℝ) :
    lowerCutoffIdx N fs fLow =
      by classical exact if h : ∃ k, k < N ∧ fLow ≤ freqGrid N fs k then Nat.find h else 0 :=
  rfl

/-- When `0 < N`, `lowerCutoffIdx N fs fLow` is strictly less than `N`. -/
theorem lowerCutoffIdx_lt {N : ℕ} (hN : 0 < N) (fs fLow : ℝ) :
    lowerCutoffIdx N fs fLow < N := by
  rw [lowerCutoffIdx_def]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact hN

private theorem lowerCutoffIdx_le_of_le {N : ℕ} {fs fLow : ℝ} {k : ℕ} (hk : k < N)
    (hfk : fLow ≤ freqGrid N fs k) :
    lowerCutoffIdx N fs fLow ≤ k := by
  have hex : ∃ j, j < N ∧ fLow ≤ freqGrid N fs j := ⟨k, hk, hfk⟩
  rw [lowerCutoffIdx_def]
  split_ifs
  exact Nat.find_min' hex ⟨hk, hfk⟩

/-- When `0 < N`, `0 < fs`, and `fLow` does not exceed the Nyquist-adjacent grid top
`freqGrid N fs (N - 1)`, the grid frequency at `lowerCutoffIdx N fs fLow` is at least `fLow`. -/
theorem le_freqGrid_lowerCutoffIdx {N : ℕ} {fs fLow : ℝ} (hN : 0 < N) (hfs : 0 < fs)
    (hfLow : fLow ≤ freqGrid N fs (N - 1)) :
    fLow ≤ freqGrid N fs (lowerCutoffIdx N fs fLow) := by
  rcases le_or_gt fLow 0 with hfLow0 | _
  · exact hfLow0.trans (mul_nonneg (div_nonneg hfs.le (Nat.cast_nonneg N)) (Nat.cast_nonneg _))
  · have hex : ∃ k, k < N ∧ fLow ≤ freqGrid N fs k :=
      ⟨N - 1, Nat.sub_lt hN Nat.one_pos, hfLow⟩
    rw [lowerCutoffIdx_def]
    split_ifs
    exact (Nat.find_spec hex).2

/-- For `k < N`, `lowerCutoffIdx N fs fLow ≤ k` if and only if `fLow ≤ freqGrid N fs k`
(assuming `0 < N`, `0 < fs`, and `fLow ≤ freqGrid N fs (N - 1)`). -/
theorem lowerCutoffIdx_le_iff {N : ℕ} {fs fLow : ℝ} {k : ℕ} (hN : 0 < N) (hfs : 0 < fs)
    (hfLow : fLow ≤ freqGrid N fs (N - 1)) (hk : k < N) :
    lowerCutoffIdx N fs fLow ≤ k ↔ fLow ≤ freqGrid N fs k := by
  constructor
  · intro hle
    exact (le_freqGrid_lowerCutoffIdx hN hfs hfLow).trans
      ((strictMono_freqGrid hN hfs).monotone hle)
  · intro hfk
    exact lowerCutoffIdx_le_of_le hk hfk

/-- If `0 < N`, `0 < fs`, `0 ≤ fLow ≤ fHigh`, and at least one grid bin lies in `[fLow, fHigh]`,
then `lowerCutoffIdx N fs fLow ≤ upperCutoffIdx N fs fHigh`. -/
theorem lowerCutoffIdx_le_upperCutoffIdx {N : ℕ} {fs fLow fHigh : ℝ} (hN : 0 < N) (hfs : 0 < fs)
    (hfLow : 0 ≤ fLow) (hLowHigh : fLow ≤ fHigh)
    (hex : ∃ k < N, fLow ≤ freqGrid N fs k ∧ freqGrid N fs k ≤ fHigh) :
    lowerCutoffIdx N fs fLow ≤ upperCutoffIdx N fs fHigh := by
  obtain ⟨k, hkN, hkLow, hkHigh⟩ := hex
  have h1 : lowerCutoffIdx N fs fLow ≤ k := lowerCutoffIdx_le_of_le hkN hkLow
  have h2 : k ≤ upperCutoffIdx N fs fHigh :=
    (le_upperCutoffIdx_iff hN hfs (hfLow.trans hLowHigh) hkN).mpr hkHigh
  exact h1.trans h2

/-- Unique bin index `k < N` where `freqGrid N fs k = fPt`, or `none` if no such bin exists. -/
noncomputable def pointFreqIdx (N : ℕ) (fs fPt : ℝ) : Option ℕ := by
  classical
  exact if h : ∃ k, k < N ∧ freqGrid N fs k = fPt then some (Nat.find h) else none

/-- Definitional characterization of `pointFreqIdx`. -/
theorem pointFreqIdx_def (N : ℕ) (fs fPt : ℝ) :
    pointFreqIdx N fs fPt =
      by classical
         exact if h : ∃ k, k < N ∧ freqGrid N fs k = fPt then some (Nat.find h) else none :=
  rfl

/-- For `0 < N` and `0 < fs`, `pointFreqIdx N fs fPt = some k` if and only if `k < N` and
`freqGrid N fs k = fPt`. -/
theorem pointFreqIdx_eq_some_iff {N : ℕ} {fs : ℝ} (hN : 0 < N) (hfs : 0 < fs) (fPt : ℝ)
    (k : ℕ) :
    pointFreqIdx N fs fPt = some k ↔ k < N ∧ freqGrid N fs k = fPt := by
  rw [pointFreqIdx_def]
  constructor
  · intro hsome
    split_ifs at hsome with h
    simp only [Option.some.injEq] at hsome
    subst hsome
    exact Nat.find_spec h
  · rintro ⟨hkN, hfk⟩
    have hex : ∃ j, j < N ∧ freqGrid N fs j = fPt := ⟨k, hkN, hfk⟩
    split_ifs
    rw [Option.some.injEq]
    exact (strictMono_freqGrid hN hfs).injective ((Nat.find_spec hex).2.trans hfk.symm)

/-! ### Shifted-symmetric, DC-preserving, point, and naive unshifted masks -/

/-- Shifted-symmetric interval filter mask on natural-number bin indices `k`, zeroing `[0, k₂)`,
`(k₁, N - k₁)`, and `(N - k₂, ∞)` while keeping `[k₂, k₁]` and `[N - k₁, N - k₂]`. -/
def shiftedIntervalMaskNat (N k₂ k₁ k : ℕ) : ℝ :=
  if k < k₂ ∨ (k₁ < k ∧ k < N - k₁) ∨ N - k₂ < k then 0 else 1

/-- Definitional unfolding for `shiftedIntervalMaskNat`. -/
theorem shiftedIntervalMaskNat_def (N k₂ k₁ k : ℕ) :
    shiftedIntervalMaskNat N k₂ k₁ k =
      if k < k₂ ∨ (k₁ < k ∧ k < N - k₁) ∨ N - k₂ < k then 0 else 1 :=
  rfl

/-- Shifted-symmetric interval filter mask on `ZMod N`, evaluated via `k.val`. -/
def shiftedIntervalMask (N k₂ k₁ : ℕ) (k : ZMod N) : ℝ :=
  shiftedIntervalMaskNat N k₂ k₁ k.val

/-- Definitional unfolding for `shiftedIntervalMask`. -/
theorem shiftedIntervalMask_def (N k₂ k₁ : ℕ) (k : ZMod N) :
    shiftedIntervalMask N k₂ k₁ k = shiftedIntervalMaskNat N k₂ k₁ k.val :=
  rfl

/-- Simp normal form for `shiftedIntervalMask`. -/
@[simp, grind =]
theorem shiftedIntervalMask_apply (N k₂ k₁ : ℕ) (k : ZMod N) :
    shiftedIntervalMask N k₂ k₁ k = shiftedIntervalMaskNat N k₂ k₁ k.val :=
  rfl

/-- Every entry of `shiftedIntervalMaskNat` is either `0` or `1`. -/
theorem shiftedIntervalMaskNat_zero_or_one (N k₂ k₁ k : ℕ) :
    shiftedIntervalMaskNat N k₂ k₁ k = 0 ∨ shiftedIntervalMaskNat N k₂ k₁ k = 1 := by
  rw [shiftedIntervalMaskNat_def]
  split_ifs <;> simp

/-- Every entry of `shiftedIntervalMask` is either `0` or `1`. -/
theorem shiftedIntervalMask_zero_or_one (N k₂ k₁ : ℕ) (k : ZMod N) :
    shiftedIntervalMask N k₂ k₁ k = 0 ∨ shiftedIntervalMask N k₂ k₁ k = 1 :=
  shiftedIntervalMaskNat_zero_or_one N k₂ k₁ k.val

/-- Passband characterization of `shiftedIntervalMaskNat`: for `k < N` and `k₂ ≤ k₁ < N`, the
mask equals `1` if and only if `k ∈ [k₂, k₁] ∪ [N - k₁, N - k₂]`. -/
theorem shiftedIntervalMaskNat_eq_one_iff {N k₂ k₁ k : ℕ} (hk : k < N) (hk₂₁ : k₂ ≤ k₁)
    (hk₁ : k₁ < N) :
    shiftedIntervalMaskNat N k₂ k₁ k = 1 ↔
      k₂ ≤ k ∧ k ≤ N - k₂ ∧ (k ≤ k₁ ∨ N - k₁ ≤ k) := by
  have hk_lt : (k : ℤ) < N := Int.ofNat_lt.mpr hk
  rw [shiftedIntervalMaskNat_def]
  split_ifs with h <;> simp only [zero_ne_one, false_iff, true_iff] <;>
    zify [hk₁.le, hk₂₁.trans hk₁.le] at * <;> omega

/-- Any positive-frequency bin `k` in `[k₂, k₁]` with `2 * k₁ ≤ N` lies in the passband of
`shiftedIntervalMask N k₂ k₁`. -/
theorem shiftedIntervalMask_eq_one_of_mem_Icc {N k₂ k₁ k : ℕ} (hk₂ : k₂ ≤ k) (hk₁ : k ≤ k₁)
    (hN : 2 * k₁ ≤ N) :
    shiftedIntervalMask N k₂ k₁ (k : ZMod N) = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hk0 : k = 0 := by omega
    have hk₂0 : k₂ = 0 := by omega
    subst hk0 hk₂0
    simp [shiftedIntervalMaskNat_def]
  · have hkN : k < N := by omega
    rw [shiftedIntervalMask_apply, ZMod.val_cast_of_lt hkN, shiftedIntervalMaskNat_def]
    split_ifs with h <;> first | omega | rfl

/-- Conjugate symmetry of `shiftedIntervalMask` on `ZMod N` for `NeZero N`: evaluating at `-k`
equals evaluating at `k`. -/
theorem shiftedIntervalMask_neg (N : ℕ) [NeZero N] (k₂ k₁ : ℕ) (k : ZMod N) :
    shiftedIntervalMask N k₂ k₁ (-k) = shiftedIntervalMask N k₂ k₁ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hN : 0 < N := NeZero.pos N
    have hlt : k.val < N := ZMod.val_lt k
    have hpos : 0 < k.val :=
      Nat.pos_of_ne_zero fun hv => hk0 (by rw [← ZMod.natCast_zmod_val k, hv, Nat.cast_zero])
    have hneg : (-k).val = N - k.val := by
      rw [ZMod.neg_val' k, Nat.mod_eq_of_lt (by omega)]
    simp only [shiftedIntervalMask_apply, shiftedIntervalMaskNat_def, hneg]
    have hiff :
        (N - k.val < k₂ ∨ (k₁ < N - k.val ∧ N - k.val < N - k₁) ∨ N - k₂ < N - k.val) ↔
          (k.val < k₂ ∨ (k₁ < k.val ∧ k.val < N - k₁) ∨ N - k₂ < k.val) := by
      omega
    simp [hiff]

/-- Any bin `k < k₂` with `k < N` lies in the lower stopband of `shiftedIntervalMask`. -/
theorem shiftedIntervalMask_eq_zero_of_lt {N k₂ k₁ k : ℕ} (hk₂ : k < k₂) (hkN : k < N) :
    shiftedIntervalMask N k₂ k₁ (k : ZMod N) = 0 := by
  rw [shiftedIntervalMask_apply, ZMod.val_cast_of_lt hkN, shiftedIntervalMaskNat_def]
  split_ifs with h
  · rfl
  · exact absurd (Or.inl hk₂) h

/-- Any bin `k` strictly between `k₁` and `N - k₁` lies in the middle stopband of
`shiftedIntervalMask`. -/
theorem shiftedIntervalMask_eq_zero_of_mid {N k₂ k₁ k : ℕ} (hk₁ : k₁ < k) (hkN : k < N - k₁) :
    shiftedIntervalMask N k₂ k₁ (k : ZMod N) = 0 := by
  have hlt : k < N := by omega
  rw [shiftedIntervalMask_apply, ZMod.val_cast_of_lt hlt, shiftedIntervalMaskNat_def]
  split_ifs with h
  · rfl
  · exact absurd (Or.inr (Or.inl ⟨hk₁, hkN⟩)) h

/-- DC-preserving shifted-symmetric spectral mask on `ZMod N`, keeping bin `0` (signal mean)
equal to `1` and agreeing with `shiftedIntervalMask N k₂ k₁` on all nonzero bins. -/
def dcPreservingShiftedMask (N k₂ k₁ : ℕ) (k : ZMod N) : ℝ :=
  if k = 0 then 1 else shiftedIntervalMask N k₂ k₁ k

/-- Definitional unfolding for `dcPreservingShiftedMask`. -/
theorem dcPreservingShiftedMask_def (N k₂ k₁ : ℕ) (k : ZMod N) :
    dcPreservingShiftedMask N k₂ k₁ k =
      if k = 0 then 1 else shiftedIntervalMask N k₂ k₁ k :=
  rfl

/-- Simp normal form for `dcPreservingShiftedMask`. -/
@[simp, grind =]
theorem dcPreservingShiftedMask_apply (N k₂ k₁ : ℕ) (k : ZMod N) :
    dcPreservingShiftedMask N k₂ k₁ k =
      if k = 0 then 1 else shiftedIntervalMaskNat N k₂ k₁ k.val :=
  rfl

/-- The DC bin `k = 0` is always preserved with weight `1` by `dcPreservingShiftedMask`. -/
theorem dcPreservingShiftedMask_zero (N k₂ k₁ : ℕ) :
    dcPreservingShiftedMask N k₂ k₁ 0 = 1 := by
  simp

/-- Conjugate symmetry of `dcPreservingShiftedMask` on `ZMod N` for `NeZero N`. -/
theorem dcPreservingShiftedMask_neg (N : ℕ) [NeZero N] (k₂ k₁ : ℕ) (k : ZMod N) :
    dcPreservingShiftedMask N k₂ k₁ (-k) = dcPreservingShiftedMask N k₂ k₁ k := by
  rw [dcPreservingShiftedMask_def, dcPreservingShiftedMask_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (neg_eq_zero.mp h1) h2
  · exact absurd (neg_eq_zero.mpr h2) h1
  · exact shiftedIntervalMask_neg N k₂ k₁ k

/-- Every entry of `dcPreservingShiftedMask` is either `0` or `1`. -/
theorem dcPreservingShiftedMask_zero_or_one (N k₂ k₁ : ℕ) (k : ZMod N) :
    dcPreservingShiftedMask N k₂ k₁ k = 0 ∨ dcPreservingShiftedMask N k₂ k₁ k = 1 := by
  rw [dcPreservingShiftedMask_def]
  split_ifs
  · exact Or.inr rfl
  · exact shiftedIntervalMask_zero_or_one N k₂ k₁ k

/-- Single-frequency point mask on natural-number indices, keeping `i₀` and `N - i₀`. -/
def pointFreqMaskNat (N i₀ k : ℕ) : ℝ :=
  if k = i₀ ∨ k = N - i₀ then 1 else 0

/-- Definitional unfolding for `pointFreqMaskNat`. -/
theorem pointFreqMaskNat_def (N i₀ k : ℕ) :
    pointFreqMaskNat N i₀ k = if k = i₀ ∨ k = N - i₀ then 1 else 0 :=
  rfl

/-- Single-frequency point mask on `ZMod N`, evaluated via `k.val`. -/
def pointFreqMask (N i₀ : ℕ) (k : ZMod N) : ℝ :=
  pointFreqMaskNat N i₀ k.val

/-- Definitional unfolding for `pointFreqMask`. -/
theorem pointFreqMask_def (N i₀ : ℕ) (k : ZMod N) :
    pointFreqMask N i₀ k = pointFreqMaskNat N i₀ k.val :=
  rfl

/-- Simp normal form for `pointFreqMask`. -/
@[simp, grind =]
theorem pointFreqMask_apply (N i₀ : ℕ) (k : ZMod N) :
    pointFreqMask N i₀ k = pointFreqMaskNat N i₀ k.val :=
  rfl

/-- For `i₀ < N`, `pointFreqMask N i₀` evaluates to `1` at the target bin `(i₀ : ZMod N)`. -/
theorem pointFreqMask_self {N i₀ : ℕ} (hi₀ : i₀ < N) :
    pointFreqMask N i₀ (i₀ : ZMod N) = 1 := by
  rw [pointFreqMask_apply, ZMod.val_cast_of_lt hi₀, pointFreqMaskNat_def]
  simp

/-- For `i₀ < N`, `pointFreqMask N i₀` evaluates to `1` at the conjugate bin `-(i₀ : ZMod N)`. -/
theorem pointFreqMask_neg_self {N i₀ : ℕ} (hi₀ : i₀ < N) :
    pointFreqMask N i₀ (-(i₀ : ZMod N)) = 1 := by
  have : NeZero N := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos i₀ with rfl | hi₀pos
  · simp [pointFreqMaskNat_def]
  · have hval : ((i₀ : ℕ) : ZMod N).val = i₀ := ZMod.val_cast_of_lt hi₀
    have hneg : (-((i₀ : ℕ) : ZMod N)).val = N - i₀ := by
      rw [ZMod.neg_val' ((i₀ : ℕ) : ZMod N), hval, Nat.mod_eq_of_lt (by omega)]
    rw [pointFreqMask_apply, hneg, pointFreqMaskNat_def]
    simp

/-- Conjugate symmetry of `pointFreqMask` on `ZMod N` for `NeZero N`. -/
theorem pointFreqMask_neg (N : ℕ) [NeZero N] (i₀ : ℕ) (k : ZMod N) :
    pointFreqMask N i₀ (-k) = pointFreqMask N i₀ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hN : 0 < N := NeZero.pos N
    have hlt : k.val < N := ZMod.val_lt k
    have hpos : 0 < k.val :=
      Nat.pos_of_ne_zero fun hv => hk0 (by rw [← ZMod.natCast_zmod_val k, hv, Nat.cast_zero])
    have hneg : (-k).val = N - k.val := by
      rw [ZMod.neg_val' k, Nat.mod_eq_of_lt (by omega)]
    simp only [pointFreqMask_apply, pointFreqMaskNat_def, hneg]
    have hiff : (N - k.val = i₀ ∨ N - k.val = N - i₀) ↔ (k.val = i₀ ∨ k.val = N - i₀) := by
      omega
    simp [hiff]

/-- Every entry of `pointFreqMask` is either `0` or `1`. -/
theorem pointFreqMask_zero_or_one (N i₀ : ℕ) (k : ZMod N) :
    pointFreqMask N i₀ k = 0 ∨ pointFreqMask N i₀ k = 1 := by
  rw [pointFreqMask_apply, pointFreqMaskNat_def]
  split_ifs <;> simp

/-- For `i₀ < N`, `pointFreqMask N i₀` coincides with the degenerate shifted-interval mask on the
singleton interval `[min i₀ (N - i₀), min i₀ (N - i₀)]`. -/
theorem pointFreqMask_eq_shiftedIntervalMask {N i₀ : ℕ} (hi₀ : i₀ < N) (k : ZMod N) :
    pointFreqMask N i₀ k =
      shiftedIntervalMask N (min i₀ (N - i₀)) (min i₀ (N - i₀)) k := by
  have : NeZero N := ⟨by omega⟩
  have hkN : k.val < N := ZMod.val_lt k
  rw [pointFreqMask_apply, pointFreqMaskNat_def, shiftedIntervalMask_apply,
    shiftedIntervalMaskNat_def]
  split_ifs with h1 h2 h2
  · exfalso
    omega
  · rfl
  · rfl
  · exfalso
    omega

/-- When `2 * i₀ ≤ N`, `pointFreqMask N i₀` equals `shiftedIntervalMask N i₀ i₀`. -/
theorem pointFreqMask_eq_shiftedIntervalMask_of_le {N i₀ : ℕ} (hNyq : 2 * i₀ ≤ N) (k : ZMod N) :
    pointFreqMask N i₀ k = shiftedIntervalMask N i₀ i₀ k := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hi0 : i₀ = 0 := by omega
    subst hi0
    rw [pointFreqMask_apply, pointFreqMaskNat_def, shiftedIntervalMask_apply,
      shiftedIntervalMaskNat_def]
    split_ifs <;> first | omega | rfl
  · have hi₀ : i₀ < N := by omega
    have hmin : min i₀ (N - i₀) = i₀ := Nat.min_eq_left (by omega)
    simpa [hmin] using pointFreqMask_eq_shiftedIntervalMask hi₀ k

/-- Naive unshifted interval mask on natural-number indices (corresponding to `shift_sim = False`),
zeroing `< k₂`, `(k₁, N - k₁ - 1)`, and `≥ N - k₂`. -/
def unshiftedIntervalMaskNat (N k₂ k₁ k : ℕ) : ℝ :=
  if k < k₂ ∨ (k₁ < k ∧ k < N - k₁ - 1) ∨ N - k₂ ≤ k then 0 else 1

/-- Definitional unfolding for `unshiftedIntervalMaskNat`. -/
theorem unshiftedIntervalMaskNat_def (N k₂ k₁ k : ℕ) :
    unshiftedIntervalMaskNat N k₂ k₁ k =
      if k < k₂ ∨ (k₁ < k ∧ k < N - k₁ - 1) ∨ N - k₂ ≤ k then 0 else 1 :=
  rfl

/-- Naive unshifted interval mask on `ZMod N`, evaluated via `k.val`. -/
def unshiftedIntervalMask (N k₂ k₁ : ℕ) (k : ZMod N) : ℝ :=
  unshiftedIntervalMaskNat N k₂ k₁ k.val

/-- Definitional unfolding for `unshiftedIntervalMask`. -/
theorem unshiftedIntervalMask_def (N k₂ k₁ : ℕ) (k : ZMod N) :
    unshiftedIntervalMask N k₂ k₁ k = unshiftedIntervalMaskNat N k₂ k₁ k.val :=
  rfl

/-- Simp normal form for `unshiftedIntervalMask`. -/
@[simp, grind =]
theorem unshiftedIntervalMask_apply (N k₂ k₁ : ℕ) (k : ZMod N) :
    unshiftedIntervalMask N k₂ k₁ k = unshiftedIntervalMaskNat N k₂ k₁ k.val :=
  rfl

/-- Passband characterization of `unshiftedIntervalMaskNat` for `k < N`, `k₂ ≤ k₁`, and
`k₁ + 1 ≤ N`. -/
theorem unshiftedIntervalMaskNat_eq_one_iff {N k₂ k₁ k : ℕ} (hk : k < N) (hk₂₁ : k₂ ≤ k₁)
    (hk₁ : k₁ + 1 ≤ N) :
    unshiftedIntervalMaskNat N k₂ k₁ k = 1 ↔
      k₂ ≤ k ∧ k < N - k₂ ∧ (k ≤ k₁ ∨ N - k₁ - 1 ≤ k) := by
  rw [unshiftedIntervalMaskNat_def]
  split_ifs with h <;> simp only [zero_ne_one, false_iff, true_iff] <;>
    zify [hk.le, hk₁, (hk₂₁.trans (Nat.le_of_succ_le hk₁))] at * <;> omega

/-- Broken conjugate symmetry of `unshiftedIntervalMask`: whenever `1 ≤ k₂ ≤ k₁` and
`2 * k₁ + 3 ≤ N`, `unshiftedIntervalMask` keeps `k₂` (`1`) while zeroing `-k₂` (`0`), and zeroes
`k₁ + 1` (`0`) while keeping `-(k₁ + 1)` (`1`). -/
theorem unshiftedIntervalMask_asymmetry {N k₂ k₁ : ℕ} [NeZero N] (hk₂ : 1 ≤ k₂)
    (hk₂₁ : k₂ ≤ k₁) (hN : 2 * k₁ + 3 ≤ N) :
    unshiftedIntervalMask N k₂ k₁ (k₂ : ZMod N) = 1 ∧
      unshiftedIntervalMask N k₂ k₁ (-(k₂ : ZMod N)) = 0 ∧
      unshiftedIntervalMask N k₂ k₁ ((k₁ + 1 : ℕ) : ZMod N) = 0 ∧
      unshiftedIntervalMask N k₂ k₁ (-((k₁ + 1 : ℕ) : ZMod N)) = 1 := by
  have hk₂N : k₂ < N := by omega
  have hk₁1N : k₁ + 1 < N := by omega
  have hk₂val : ((k₂ : ℕ) : ZMod N).val = k₂ := ZMod.val_cast_of_lt hk₂N
  have hk₁1val : (((k₁ + 1 : ℕ) : ZMod N)).val = k₁ + 1 := ZMod.val_cast_of_lt hk₁1N
  have hk₂neg : (-((k₂ : ℕ) : ZMod N)).val = N - k₂ := by
    rw [ZMod.neg_val' ((k₂ : ℕ) : ZMod N), hk₂val, Nat.mod_eq_of_lt (by omega)]
  have hk₁1neg : (-(((k₁ + 1 : ℕ) : ZMod N))).val = N - (k₁ + 1) := by
    rw [ZMod.neg_val' (((k₁ + 1 : ℕ) : ZMod N)), hk₁1val, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [unshiftedIntervalMask_apply, hk₂val, unshiftedIntervalMaskNat_def]
    split_ifs with h
    · exfalso; omega
    · rfl
  · rw [unshiftedIntervalMask_apply, hk₂neg, unshiftedIntervalMaskNat_def]
    split_ifs with h
    · rfl
    · exfalso; omega
  · rw [unshiftedIntervalMask_apply, hk₁1val, unshiftedIntervalMaskNat_def]
    split_ifs with h
    · rfl
    · exfalso; omega
  · rw [unshiftedIntervalMask_apply, hk₁1neg, unshiftedIntervalMaskNat_def]
    split_ifs with h
    · exfalso; omega
    · rfl

/-- Shifted-symmetric low-pass mask on `ZMod N` passing bins `[0, k₁]` and `[N - k₁, N - 1]`. -/
def lowPassMask (N k₁ : ℕ) (k : ZMod N) : ℝ :=
  shiftedIntervalMask N 0 k₁ k

/-- Definitional unfolding for `lowPassMask`. -/
theorem lowPassMask_def (N k₁ : ℕ) (k : ZMod N) :
    lowPassMask N k₁ k = shiftedIntervalMask N 0 k₁ k :=
  rfl

/-- Simp normal form for `lowPassMask`. -/
@[simp, grind =]
theorem lowPassMask_apply (N k₁ : ℕ) (k : ZMod N) :
    lowPassMask N k₁ k = shiftedIntervalMaskNat N 0 k₁ k.val :=
  rfl

/-- Conjugate symmetry of `lowPassMask` on `ZMod N` for `NeZero N`. -/
theorem lowPassMask_neg (N : ℕ) [NeZero N] (k₁ : ℕ) (k : ZMod N) :
    lowPassMask N k₁ (-k) = lowPassMask N k₁ k :=
  shiftedIntervalMask_neg N 0 k₁ k

/-- Every entry of `lowPassMask` is either `0` or `1`. -/
theorem lowPassMask_zero_or_one (N k₁ : ℕ) (k : ZMod N) :
    lowPassMask N k₁ k = 0 ∨ lowPassMask N k₁ k = 1 :=
  shiftedIntervalMask_zero_or_one N 0 k₁ k

/-- Shifted-symmetric high-pass mask on `ZMod N` passing bins `[k₂, N / 2]` and
`[N - N / 2, N - k₂]`. -/
def highPassMask (N k₂ : ℕ) (k : ZMod N) : ℝ :=
  shiftedIntervalMask N k₂ (N / 2) k

/-- Definitional unfolding for `highPassMask`. -/
theorem highPassMask_def (N k₂ : ℕ) (k : ZMod N) :
    highPassMask N k₂ k = shiftedIntervalMask N k₂ (N / 2) k :=
  rfl

/-- Simp normal form for `highPassMask`. -/
@[simp, grind =]
theorem highPassMask_apply (N k₂ : ℕ) (k : ZMod N) :
    highPassMask N k₂ k = shiftedIntervalMaskNat N k₂ (N / 2) k.val :=
  rfl

/-- Conjugate symmetry of `highPassMask` on `ZMod N` for `NeZero N`. -/
theorem highPassMask_neg (N : ℕ) [NeZero N] (k₂ : ℕ) (k : ZMod N) :
    highPassMask N k₂ (-k) = highPassMask N k₂ k :=
  shiftedIntervalMask_neg N k₂ (N / 2) k

/-- Every entry of `highPassMask` is either `0` or `1`. -/
theorem highPassMask_zero_or_one (N k₂ : ℕ) (k : ZMod N) :
    highPassMask N k₂ k = 0 ∨ highPassMask N k₂ k = 1 :=
  shiftedIntervalMask_zero_or_one N k₂ (N / 2) k

/-- Shifted-symmetric band-stop mask on `ZMod N` attenuating `[k₂, k₁]` and its conjugate
partners while passing all complementary bins. -/
def bandStopMask (N k₂ k₁ : ℕ) (k : ZMod N) : ℝ :=
  1 - shiftedIntervalMask N k₂ k₁ k

/-- Definitional unfolding for `bandStopMask`. -/
theorem bandStopMask_def (N k₂ k₁ : ℕ) (k : ZMod N) :
    bandStopMask N k₂ k₁ k = 1 - shiftedIntervalMask N k₂ k₁ k :=
  rfl

/-- Simp normal form for `bandStopMask`. -/
@[simp, grind =]
theorem bandStopMask_apply (N k₂ k₁ : ℕ) (k : ZMod N) :
    bandStopMask N k₂ k₁ k = 1 - shiftedIntervalMaskNat N k₂ k₁ k.val :=
  rfl

/-- Complementary partition of unity between `shiftedIntervalMask` and `bandStopMask`. -/
theorem shiftedIntervalMask_add_bandStopMask (N k₂ k₁ : ℕ) (k : ZMod N) :
    shiftedIntervalMask N k₂ k₁ k + bandStopMask N k₂ k₁ k = 1 := by
  rw [bandStopMask_def]
  ring

/-- Conjugate symmetry of `bandStopMask` on `ZMod N` for `NeZero N`. -/
theorem bandStopMask_neg (N : ℕ) [NeZero N] (k₂ k₁ : ℕ) (k : ZMod N) :
    bandStopMask N k₂ k₁ (-k) = bandStopMask N k₂ k₁ k := by
  rw [bandStopMask_def, bandStopMask_def, shiftedIntervalMask_neg]

/-- Every entry of `bandStopMask` is either `0` or `1`. -/
theorem bandStopMask_zero_or_one (N k₂ k₁ : ℕ) (k : ZMod N) :
    bandStopMask N k₂ k₁ k = 0 ∨ bandStopMask N k₂ k₁ k = 1 := by
  rcases shiftedIntervalMask_zero_or_one N k₂ k₁ k with h | h <;>
    · rw [bandStopMask_def, h]
      norm_num

/-! ### 0-based Python and 1-based R / MATLAB indexing translations -/

/-- 0-based Python zeroed-index predicate for `shift_sim = True` using half-open slices
`(k₁ + 1):(N - k₁)`, `:k₂`, and `(N - k₂ + 1):`. -/
def pythonShiftedZeroed (N k₂ k₁ k : ℕ) : Bool :=
  decide ((k₁ + 1 ≤ k ∧ k < N - k₁) ∨ k < k₂ ∨ (N - k₂ + 1 ≤ k ∧ k < N))

/-- Definitional unfolding for `pythonShiftedZeroed`. -/
theorem pythonShiftedZeroed_def (N k₂ k₁ k : ℕ) :
    pythonShiftedZeroed N k₂ k₁ k =
      decide ((k₁ + 1 ≤ k ∧ k < N - k₁) ∨ k < k₂ ∨ (N - k₂ + 1 ≤ k ∧ k < N)) :=
  rfl

/-- Spectral mask induced by the 0-based Python half-open slice rule on `k < N`. -/
def pythonShiftedMask (N k₂ k₁ k : ℕ) : ℝ :=
  if pythonShiftedZeroed N k₂ k₁ k then 0 else 1

/-- Definitional unfolding for `pythonShiftedMask`. -/
theorem pythonShiftedMask_def (N k₂ k₁ k : ℕ) :
    pythonShiftedMask N k₂ k₁ k = if pythonShiftedZeroed N k₂ k₁ k then 0 else 1 :=
  rfl

/-- For every `k < N` and arbitrary `k₂, k₁`, the 0-based Python half-open slice rule coincides
with `shiftedIntervalMaskNat N k₂ k₁ k`. -/
theorem pythonShiftedMask_eq_shiftedIntervalMaskNat {N k₂ k₁ k : ℕ} (hk : k < N) :
    pythonShiftedMask N k₂ k₁ k = shiftedIntervalMaskNat N k₂ k₁ k := by
  have hiff :
      ((k₁ + 1 ≤ k ∧ k < N - k₁) ∨ k < k₂ ∨ (N - k₂ + 1 ≤ k ∧ k < N)) ↔
        (k < k₂ ∨ (k₁ < k ∧ k < N - k₁) ∨ N - k₂ < k) := by
    omega
  simp only [pythonShiftedMask_def, pythonShiftedZeroed_def, shiftedIntervalMaskNat_def,
    decide_eq_true_eq, hiff]

/-- 1-based R / MATLAB zeroed-index predicate for `shift_sim = TRUE` on 1-based index
`r ∈ {1, ..., N}` with 1-based cutoff bounds `r₂ = k₂ + 1` and `r₁ = k₁ + 1`. -/
def rMatlabShiftedZeroed1Based (N r₂ r₁ r : ℕ) : Bool :=
  decide ((r₁ + 1 ≤ r ∧ r ≤ N - r₁ + 1) ∨ (1 ≤ r ∧ r ≤ r₂ - 1) ∨ (N - r₂ + 3 ≤ r ∧ r ≤ N))

/-- Definitional unfolding for `rMatlabShiftedZeroed1Based`. -/
theorem rMatlabShiftedZeroed1Based_def (N r₂ r₁ r : ℕ) :
    rMatlabShiftedZeroed1Based N r₂ r₁ r =
      decide ((r₁ + 1 ≤ r ∧ r ≤ N - r₁ + 1) ∨ (1 ≤ r ∧ r ≤ r₂ - 1) ∨
        (N - r₂ + 3 ≤ r ∧ r ≤ N)) :=
  rfl

/-- Spectral mask induced by the 1-based MATLAB monotone slice rule on 0-based index `k`. -/
def rMatlabShiftedMask (N k₂ k₁ k : ℕ) : ℝ :=
  if rMatlabShiftedZeroed1Based N (k₂ + 1) (k₁ + 1) (k + 1) then 0 else 1

/-- Definitional unfolding for `rMatlabShiftedMask`. -/
theorem rMatlabShiftedMask_def (N k₂ k₁ k : ℕ) :
    rMatlabShiftedMask N k₂ k₁ k =
      if rMatlabShiftedZeroed1Based N (k₂ + 1) (k₁ + 1) (k + 1) then 0 else 1 :=
  rfl

/-- For `k₂ ≤ k₁ < N` and `k < N`, the 1-based MATLAB monotone slice rule coincides with
`shiftedIntervalMaskNat N k₂ k₁ k`. -/
theorem rMatlabShiftedMask_eq_shiftedIntervalMaskNat {N k₂ k₁ k : ℕ}
    (hk₂₁ : k₂ ≤ k₁) (hk₁ : k₁ < N) (hk : k < N) :
    rMatlabShiftedMask N k₂ k₁ k = shiftedIntervalMaskNat N k₂ k₁ k := by
  have hk₂1N : k₂ + 1 ≤ N := Nat.succ_le_of_lt (lt_of_le_of_lt hk₂₁ hk₁)
  have hiff :
      ((k₁ + 1 + 1 ≤ k + 1 ∧ k + 1 ≤ N - (k₁ + 1) + 1) ∨
        (1 ≤ k + 1 ∧ k + 1 ≤ k₂ + 1 - 1) ∨
        (N - (k₂ + 1) + 3 ≤ k + 1 ∧ k + 1 ≤ N)) ↔
        (k < k₂ ∨ (k₁ < k ∧ k < N - k₁) ∨ N - k₂ < k) := by
    zify [hk, hk₁, hk₂1N, hk₂₁.trans hk₁.le]
    omega
  simp only [rMatlabShiftedMask_def, rMatlabShiftedZeroed1Based_def, shiftedIntervalMaskNat_def,
    decide_eq_true_eq, hiff]

/-- Exact model of R's bidirectional sequence operator `a:b` on natural numbers: increasing
`[a, a + 1, ..., b]` when `a ≤ b`, and decreasing `[a, a - 1, ..., b]` when `b < a`. -/
def rSeq (a b : ℕ) : List ℕ :=
  if a ≤ b then List.range' a (b + 1 - a) else (List.range' b (a + 1 - b)).reverse

/-- Definitional unfolding for `rSeq`. -/
theorem rSeq_def (a b : ℕ) :
    rSeq a b =
      if a ≤ b then List.range' a (b + 1 - a) else (List.range' b (a + 1 - b)).reverse :=
  rfl

/-- Membership in `rSeq a b` when `a ≤ b`. -/
theorem mem_rSeq_iff_of_le {a b r : ℕ} (hab : a ≤ b) :
    r ∈ rSeq a b ↔ a ≤ r ∧ r ≤ b := by
  rw [rSeq_def]
  split_ifs
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨r - a, by omega, by omega⟩

/-- Membership in `rSeq a b` when `b < a`. -/
theorem mem_rSeq_iff_of_gt {a b r : ℕ} (hba : b < a) :
    r ∈ rSeq a b ↔ b ≤ r ∧ r ≤ a := by
  rw [rSeq_def]
  split_ifs
  · omega
  · rw [List.mem_reverse, List.mem_range']
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨r - b, by omega, by omega⟩

/-- When `3 ≤ r₂ ≤ N`, the R slice `rSeq (N - r₂ + 3) N` is non-decreasing, stays within
`1..N`, and matches `{r | N - r₂ + 3 ≤ r ∧ r ≤ N}`. -/
theorem rSeq_upper_slice_eq_of_three_le {N r₂ : ℕ} (hr₂ : 3 ≤ r₂) (hr₂N : r₂ ≤ N) :
    (∀ r ∈ rSeq (N - r₂ + 3) N, r ≤ N) ∧
      ∀ r, r ∈ rSeq (N - r₂ + 3) N ↔ N - r₂ + 3 ≤ r ∧ r ≤ N := by
  have hle : N - r₂ + 3 ≤ N := by omega
  refine ⟨?_, fun r => mem_rSeq_iff_of_le hle⟩
  intro r hr
  exact ((mem_rSeq_iff_of_le hle).mp hr).2

/-- 1-based R zeroing predicate using exact bidirectional `rSeq` slices. -/
def rExactShiftedZeroed1Based (N r₂ r₁ r : ℕ) : Bool :=
  decide (r ∈ rSeq (r₁ + 1) (N - r₁ + 1) ∨
    r ∈ rSeq 1 (r₂ - 1) ∨ r ∈ rSeq (N - r₂ + 3) N)

/-- Definitional unfolding for `rExactShiftedZeroed1Based`. -/
theorem rExactShiftedZeroed1Based_def (N r₂ r₁ r : ℕ) :
    rExactShiftedZeroed1Based N r₂ r₁ r =
      decide (r ∈ rSeq (r₁ + 1) (N - r₁ + 1) ∨
        r ∈ rSeq 1 (r₂ - 1) ∨ r ∈ rSeq (N - r₂ + 3) N) :=
  rfl

/-- Spectral mask induced by the exact R slice zeroing rule on 0-based index `k`. -/
def rExactShiftedMask (N k₂ k₁ k : ℕ) : ℝ :=
  if rExactShiftedZeroed1Based N (k₂ + 1) (k₁ + 1) (k + 1) then 0 else 1

/-- Definitional unfolding for `rExactShiftedMask`. -/
theorem rExactShiftedMask_def (N k₂ k₁ k : ℕ) :
    rExactShiftedMask N k₂ k₁ k =
      if rExactShiftedZeroed1Based N (k₂ + 1) (k₁ + 1) (k + 1) then 0 else 1 :=
  rfl

/-- For `2 ≤ k₂ ≤ k₁`, `2 * k₁ + 2 ≤ N`, and `k < N`, all three R slices are non-decreasing and
`rExactShiftedMask N k₂ k₁ k` coincides with `shiftedIntervalMaskNat N k₂ k₁ k`. -/
theorem rExactShiftedMask_eq_shiftedIntervalMaskNat {N k₂ k₁ k : ℕ} (hk₂ : 2 ≤ k₂)
    (hk₂₁ : k₂ ≤ k₁) (hNyq : 2 * k₁ + 2 ≤ N) (hk : k < N) :
    rExactShiftedMask N k₂ k₁ k = shiftedIntervalMaskNat N k₂ k₁ k := by
  have hk₁ : k₁ < N := by omega
  have h1 : k₁ + 1 + 1 ≤ N - (k₁ + 1) + 1 := by omega
  have h2 : 1 ≤ k₂ + 1 - 1 := by omega
  have h3 : N - (k₂ + 1) + 3 ≤ N := by omega
  have hbool : rExactShiftedZeroed1Based N (k₂ + 1) (k₁ + 1) (k + 1) =
      rMatlabShiftedZeroed1Based N (k₂ + 1) (k₁ + 1) (k + 1) := by
    rw [rExactShiftedZeroed1Based_def, rMatlabShiftedZeroed1Based_def, decide_eq_decide,
      mem_rSeq_iff_of_le h1, mem_rSeq_iff_of_le h2, mem_rSeq_iff_of_le h3]
  rw [rExactShiftedMask_def, hbool, ← rMatlabShiftedMask_def]
  exact rMatlabShiftedMask_eq_shiftedIntervalMaskNat hk₂₁ hk₁ hk

/-- Fundamental-bin boundary discrepancy in the 1-based R implementation (`N = 8`, `k₂ = 1`,
`k₁ = 2`, so `r₂ = 2` and `r₁ = 3`): `N - r₂ + 3 = N + 1 > N`, so R's slice `(N - r₂ + 3):N`
evaluates to `[9, 8]`, hitting both the out-of-bounds index `9 = N + 1` and the conjugate
fundamental bin `r = 8` (`k = 7`), breaking conjugate symmetry (`rExactShiftedMask 8 1 2 1 = 1`
while `rExactShiftedMask 8 1 2 7 = 0`), whereas the truncated interval `rMatlabShiftedMask` keeps
both `k = 1` and `k = 7`. -/
theorem erratum_rMatlab_fundamental_bin_asymmetry :
    8 - 2 + 3 = 8 + 1 ∧
      8 ∈ rSeq (8 - 2 + 3) 8 ∧
      8 + 1 ∈ rSeq (8 - 2 + 3) 8 ∧
      rExactShiftedMask 8 1 2 1 = 1 ∧
      rExactShiftedMask 8 1 2 7 = 0 ∧
      rMatlabShiftedMask 8 1 2 1 = 1 ∧
      rMatlabShiftedMask 8 1 2 7 = 1 := by
  have h1 : rExactShiftedZeroed1Based 8 2 3 2 = false := by decide
  have h2 : rExactShiftedZeroed1Based 8 2 3 8 = true := by decide
  have h3 : rMatlabShiftedZeroed1Based 8 2 3 2 = false := by decide
  have h4 : rMatlabShiftedZeroed1Based 8 2 3 8 = false := by decide
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · simp [rExactShiftedMask_def, h1]
  · simp [rExactShiftedMask_def, h2]
  · simp [rMatlabShiftedMask_def, h3]
  · simp [rMatlabShiftedMask_def, h4]

/-- DC-inclusive lower-cutoff discrepancy in the 1-based R implementation (`N = 8`, `k₂ = 0`,
`k₁ = 2`, so `r₂ = 1` and `r₁ = 3`): R's lower slice `1:(r₂ - 1) = 1:0 = [1, 0]` zeroes the DC bin
`r = 1` (`k = 0`) and `(N - r₂ + 3):N = 10:8 = [10, 9, 8]` zeroes bin `r = 8` (`k = 7`), whereas
`shiftedIntervalMaskNat`, `pythonShiftedMask`, and `rMatlabShiftedMask` preserve both. -/
theorem erratum_r_dc_bin_zeroed :
    rSeq 1 (1 - 1) = [1, 0] ∧
      rExactShiftedMask 8 0 2 0 = 0 ∧
      rExactShiftedMask 8 0 2 7 = 0 ∧
      rMatlabShiftedMask 8 0 2 0 = 1 ∧
      rMatlabShiftedMask 8 0 2 7 = 1 ∧
      shiftedIntervalMaskNat 8 0 2 0 = 1 ∧
      shiftedIntervalMaskNat 8 0 2 7 = 1 := by
  have h1 : rExactShiftedZeroed1Based 8 1 3 1 = true := by decide
  have h2 : rExactShiftedZeroed1Based 8 1 3 8 = true := by decide
  have h3 : rMatlabShiftedZeroed1Based 8 1 3 1 = false := by decide
  have h4 : rMatlabShiftedZeroed1Based 8 1 3 8 = false := by decide
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rExactShiftedMask_def, h1]
  · simp [rExactShiftedMask_def, h2]
  · simp [rMatlabShiftedMask_def, h3]
  · simp [rMatlabShiftedMask_def, h4]
  · rw [shiftedIntervalMaskNat_def]
    split_ifs with h
    · exfalso; omega
    · rfl
  · rw [shiftedIntervalMaskNat_def]
    split_ifs with h
    · exfalso; omega
    · rfl

/-- Upper-cutoff inversion in R when `N < 2 * k₁ + 2` (e.g. `N = 8, k₂ = 2, k₁ = 4`, so
`r₂ = 3` and `r₁ = 5`): R's slice `(r₁ + 1):(N - r₁ + 1)` evaluates to `6:4 = [6, 5, 4]`,
zeroing passband bin `k₁ = 4` (`r = 5`) whereas `shiftedIntervalMaskNat` and
`rMatlabShiftedMask` keep it. -/
theorem erratum_r_upper_cutoff_inversion :
    rSeq (5 + 1) (8 - 5 + 1) = [6, 5, 4] ∧
      rExactShiftedMask 8 2 4 4 = 0 ∧
      rMatlabShiftedMask 8 2 4 4 = 1 ∧
      shiftedIntervalMaskNat 8 2 4 4 = 1 := by
  have h1 : rExactShiftedZeroed1Based 8 3 5 5 = true := by decide
  have h2 : rMatlabShiftedZeroed1Based 8 3 5 5 = false := by decide
  refine ⟨by decide, ?_, ?_, ?_⟩
  · simp [rExactShiftedMask_def, h1]
  · simp [rMatlabShiftedMask_def, h2]
  · rw [shiftedIntervalMaskNat_def]
    split_ifs with h
    · exfalso; omega
    · rfl

end Papers.arxiv_2407_13414

end
