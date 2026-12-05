module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-Gen Xia, Wei Wang, "Discrete Spectrum
   Analysis of Vector OFDM Signals", arXiv:2407.19503 (v1), https://arxiv.org/abs/2407.19503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19503.Defs

/-!
# Discrete Spectrum Analysis of VOFDM Signals (Equation (6) and Theorem 1)

This module formalizes Section II (lines 214–265) and the zero-spectrum verification setups of
Section III (lines 357–386) of Xiang-Gen Xia and Wei Wang, *Discrete Spectrum Analysis of Vector
OFDM Signals* (`arXiv:2407.19503v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.19503».dftRoot_time_freq_mul`: twiddle-factor decomposition of
  `W_{MN}^{(n₂ M + n₁)(k₁ N + k₂)}`.
* `Papers.«arxiv-2407.19503».ifft_inversion_vofdmTimeBlock`: `N`-point IFFT inversion Step `(a)`
  recovering `x k₂ n₁` from `vofdmTimeBlock x n₂ n₁`.
* `Papers.«arxiv-2407.19503».vofdmSpectrum_freqFlatIndex_eq` and
  `Papers.«arxiv-2407.19503».vofdmSpectrumVec_apply_eq`: explicit linear relationship eq. (6).
* `Papers.«arxiv-2407.19503».vofdmSpectrumVec_eq_dft_modulatedVec`,
  `Papers.«arxiv-2407.19503».eq_demodulatedVec_posDFTMatrix_mulVec_vofdmSpectrumVec`,
  `Papers.«arxiv-2407.19503».vofdmSpectrumVec_demodulated_posDFTMatrix`,
  `Papers.«arxiv-2407.19503».vofdmSpectrumVec_eq_zero_of_eq_zero`,
  `Papers.«arxiv-2407.19503».vofdmSpectrumVec_eq_zero_iff`, and
  `Papers.«arxiv-2407.19503».vofdmSpectrum_freqFlatIndex_eq_zero_of_eq_zero`: Theorem 1, its
  inverse DFT/demodulation identity, sharp equivalence, and stride-`N` zero property.
* `Papers.«arxiv-2407.19503».vofdmSpectrumVec_one`: conventional OFDM (`M = 1`) specialization.
* `Papers.«arxiv-2407.19503».counterexample_all_components_nonzero_has_zero_spectrum`,
  `Papers.«arxiv-2407.19503».counterexample_nonzero_infoVec_not_full_spectrum`,
  `Papers.«arxiv-2407.19503».counterexample_M2_N2_spectrum_vanishes`, and
  `Papers.«arxiv-2407.19503».vofdmSpectrumVec_apply_ne_zero_of_single_nonzero`:
  counterexamples and 1-sparse sharp repair for the post-Theorem 1 fullness claim when `M > 1`.
* `Papers.«arxiv-2407.19503».sim_M4_N4_first_zero`,
  `Papers.«arxiv-2407.19503».sim_M4_N4_nonzero_of_ne_zero`,
  `Papers.«arxiv-2407.19503».sim_M4_N4_joint_witness`,
  `Papers.«arxiv-2407.19503».sim_M8_N64_first_sixteen_zero`, and
  `Papers.«arxiv-2407.19503».sim_M8_N64_freqFlatIndex_zero`: Section III simulation verifications.

## Source correspondence

* `paper_1c.tex`, Section II (`\label{sec2}`), lines 214–265, eq. `(\ref{6})`, Theorem 1
  (`\begin{TT}`), and Section III (`\label{sec3}`), lines 357–386 (`arXiv:2407.19503v1`).

## Formalization notes

See `README.md#formalization-notes` for the discrepancy regarding the post-Theorem 1 fullness
claim (`paper_1c.tex`, lines 260–265), resolved here via
`counterexample_all_components_nonzero_has_zero_spectrum` and
`vofdmSpectrumVec_apply_ne_zero_of_single_nonzero`.
-/

public section

namespace Papers.arxiv_2407_19503

open Matrix Complex

/-! ### Section 1: Twiddle Factorization and IFFT Inversion -/

/-- Twiddle-factor decomposition for the `(M * N)`-point DFT kernel:
`W_{MN}^{(n₂ M + n₁)(k₁ N + k₂)} = W_{MN}^{n₁ k₂} W_M^{n₁ k₁} W_N^{n₂ k₂}`. -/
theorem dftRoot_time_freq_mul {M N : ℕ} [NeZero M] [NeZero N]
    (n₁ k₁ : Fin M) (n₂ k₂ : Fin N) :
    dftRoot (M * N) ^ ((n₂.1 * M + n₁.1) * (k₁.1 * N + k₂.1)) =
      dftRoot (M * N) ^ (n₁.1 * k₂.1) * dftRoot M ^ (n₁.1 * k₁.1) *
        dftRoot N ^ (n₂.1 * k₂.1) := by
  rw [dftRoot_pow, dftRoot_pow, dftRoot_pow, dftRoot_pow, ← Complex.exp_add, ← Complex.exp_add]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hexp :
      -2 * Real.pi * Complex.I * (((n₂.1 * M + n₁.1) * (k₁.1 * N + k₂.1) : ℕ) : ℂ) /
          ((M * N : ℕ) : ℂ) =
        (-2 * Real.pi * Complex.I * ((n₁.1 * k₂.1 : ℕ) : ℂ) / ((M * N : ℕ) : ℂ) +
          -2 * Real.pi * Complex.I * ((n₁.1 * k₁.1 : ℕ) : ℂ) / (M : ℂ) +
          -2 * Real.pi * Complex.I * ((n₂.1 * k₂.1 : ℕ) : ℂ) / (N : ℂ)) +
        -(((n₂.1 * k₁.1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
    push_cast
    field_simp
    ring
  rw [hexp, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one, mul_one]

/-- Inverting the component-wise `N`-point IFFT `vofdmTimeBlock x n₂ n₁` via the `N`-point DFT
recovers the original information symbol `x k₂ n₁`. -/
theorem ifft_inversion_vofdmTimeBlock {M N : ℕ} [NeZero N]
    (x : Fin N → Fin M → ℂ) (n₁ : Fin M) (k₂ : Fin N) :
    ((Real.sqrt N : ℂ)⁻¹) *
        ∑ n₂ : Fin N, vofdmTimeBlock x n₂ n₁ * dftRoot N ^ (n₂.1 * k₂.1) =
      x k₂ n₁ := by
  have hsum :
      ((Real.sqrt N : ℂ)⁻¹) *
          ∑ n₂ : Fin N, vofdmTimeBlock x n₂ n₁ * dftRoot N ^ (n₂.1 * k₂.1) =
        (dftMatrix N *ᵥ (posDFTMatrix N *ᵥ fun k ↦ x k n₁)) k₂ := by
    rw [Finset.mul_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    rw [dftMatrix_eq_inv_sqrt_mul_dftRoot_pow, Nat.mul_comm k₂.1 n₂.1]
    have hblk : vofdmTimeBlock x n₂ n₁ = (posDFTMatrix N *ᵥ fun k ↦ x k n₁) n₂ := by
      rw [vofdmTimeBlock_apply, Matrix.mulVec, dotProduct]
    rw [hblk]
    ring
  rw [hsum, Matrix.mulVec_mulVec, ← Matrix.conjTranspose_posDFTMatrix N,
    Matrix.posDFTMatrix_conjTranspose_mul_self N, Matrix.one_mulVec]

/-! ### Section 2: Equation (6) and Theorem 1 -/

/-- Explicit entrywise linear relationship evaluated at the flattened spectrum index
`freqFlatIndex m k = m * N + k`. -/
theorem vofdmSpectrum_freqFlatIndex_eq {M N : ℕ} [NeZero M] [NeZero N]
    (x : Fin N → Fin M → ℂ) (k : Fin N) (m : Fin M) :
    vofdmSpectrum x (freqFlatIndex m k) =
      ((Real.sqrt M : ℂ)⁻¹) *
        ∑ n : Fin M, (x k n * dftRoot (M * N) ^ (n.1 * k.1)) * dftRoot M ^ (n.1 * m.1) := by
  rw [vofdmSpectrum_apply, ← Equiv.sum_comp (timeFlatEquiv M N)]
  simp only [timeFlatEquiv_apply, vofdmSignal_timeFlatIndex]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hsqrt :
      ((Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)⁻¹) =
        ((Real.sqrt M : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg M), Complex.ofReal_mul, mul_inv, mul_comm]
  have hterm :
      (∑ n₁ : Fin M, ∑ n₂ : Fin N,
        dftMatrix (M * N) (freqFlatIndex m k) (timeFlatIndex n₂ n₁) *
          vofdmTimeBlock x n₂ n₁) =
        ((Real.sqrt M : ℂ)⁻¹) * ∑ n₁ : Fin M,
          (((Real.sqrt N : ℂ)⁻¹) *
            ∑ n₂ : Fin N, vofdmTimeBlock x n₂ n₁ * dftRoot N ^ (n₂.1 * k.1)) *
            dftRoot M ^ (n₁.1 * m.1) * dftRoot (M * N) ^ (n₁.1 * k.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    rw [dftMatrix_eq_inv_sqrt_mul_dftRoot_pow, val_freqFlatIndex, val_timeFlatIndex,
      Nat.mul_comm (m.1 * N + k.1) (n₂.1 * M + n₁.1),
      dftRoot_time_freq_mul n₁ m n₂ k, hsqrt]
    ring
  rw [hterm]
  congr 1
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [ifft_inversion_vofdmTimeBlock x n₁ k]
  ring

/-- Explicit entrywise linear relationship between the `k`-th discrete spectrum vector
`vofdmSpectrumVec x k` and the `k`-th information symbol vector `x k`. -/
theorem vofdmSpectrumVec_apply_eq {M N : ℕ} [NeZero M] [NeZero N]
    (x : Fin N → Fin M → ℂ) (k : Fin N) (m : Fin M) :
    vofdmSpectrumVec x k m =
      ((Real.sqrt M : ℂ)⁻¹) *
        ∑ n : Fin M, (x k n * dftRoot (M * N) ^ (n.1 * k.1)) * dftRoot M ^ (n.1 * m.1) := by
  rw [vofdmSpectrumVec_apply, vofdmSpectrum_freqFlatIndex_eq]

/-- The `k`-th discrete spectrum vector `vofdmSpectrumVec x k` equals the `M`-point DFT of the
twiddle-modulated information symbol vector `modulatedVec k (x k)`. -/
theorem vofdmSpectrumVec_eq_dft_modulatedVec {M N : ℕ} [NeZero M] [NeZero N]
    (x : Fin N → Fin M → ℂ) (k : Fin N) :
    vofdmSpectrumVec x k = dftMatrix M *ᵥ modulatedVec k (x k) := by
  ext m
  rw [vofdmSpectrumVec_apply_eq, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dftMatrix_eq_inv_sqrt_mul_dftRoot_pow, modulatedVec_apply, Nat.mul_comm m.1 n.1]
  ring

/-- Inverse relation recovering `x k` from `vofdmSpectrumVec x k` via `posDFTMatrix M` and
`demodulatedVec k`. -/
theorem eq_demodulatedVec_posDFTMatrix_mulVec_vofdmSpectrumVec {M N : ℕ} [NeZero M] [NeZero N]
    (x : Fin N → Fin M → ℂ) (k : Fin N) :
    x k = demodulatedVec k (posDFTMatrix M *ᵥ vofdmSpectrumVec x k) := by
  rw [vofdmSpectrumVec_eq_dft_modulatedVec, Matrix.mulVec_mulVec, Matrix.posDFTMatrix_def,
    Matrix.dftMatrix_conjTranspose_mul_self, Matrix.one_mulVec, demodulatedVec_modulatedVec]

/-- Realizing an arbitrary spectrum vector `y` at subcarrier `k` via inverse twiddle modulation
and the `M`-point IFFT. -/
theorem vofdmSpectrumVec_demodulated_posDFTMatrix {M N : ℕ} [NeZero M] [NeZero N]
    (x : Fin N → Fin M → ℂ) (k : Fin N) (y : Fin M → ℂ)
    (hxk : x k = demodulatedVec k (posDFTMatrix M *ᵥ y)) :
    vofdmSpectrumVec x k = y := by
  rw [vofdmSpectrumVec_eq_dft_modulatedVec, hxk, modulatedVec_demodulatedVec,
    Matrix.mulVec_mulVec, ← Matrix.conjTranspose_posDFTMatrix M,
    Matrix.posDFTMatrix_conjTranspose_mul_self, Matrix.one_mulVec]

/-- If the `k₀`-th information symbol vector `x k₀` is zero, then the `k₀`-th discrete spectrum
vector `vofdmSpectrumVec x k₀` is zero. -/
theorem vofdmSpectrumVec_eq_zero_of_eq_zero {M N : ℕ} [NeZero M] [NeZero N]
    (x : Fin N → Fin M → ℂ) (k₀ : Fin N) (hx : x k₀ = 0) :
    vofdmSpectrumVec x k₀ = 0 := by
  rw [vofdmSpectrumVec_eq_dft_modulatedVec, hx, modulatedVec_zero, Matrix.mulVec_zero]

/-- Sharp equivalence for zero spectrum vectors: `vofdmSpectrumVec x k₀ = 0` if and only if
`x k₀ = 0`. -/
theorem vofdmSpectrumVec_eq_zero_iff {M N : ℕ} [NeZero M] [NeZero N]
    (x : Fin N → Fin M → ℂ) (k₀ : Fin N) :
    vofdmSpectrumVec x k₀ = 0 ↔ x k₀ = 0 := by
  refine ⟨fun hy ↦ ?_, vofdmSpectrumVec_eq_zero_of_eq_zero x k₀⟩
  rw [eq_demodulatedVec_posDFTMatrix_mulVec_vofdmSpectrumVec x k₀, hy, Matrix.mulVec_zero]
  ext n
  rw [demodulatedVec_apply, Pi.zero_apply, zero_mul]

/-- Evenly-distributed stride-`N` zero property: if `x k₀ = 0`, then `vofdmSpectrum x` vanishes
at all `M` evenly spaced indices `m * N + k₀`. -/
theorem vofdmSpectrum_freqFlatIndex_eq_zero_of_eq_zero {M N : ℕ} [NeZero M] [NeZero N]
    (x : Fin N → Fin M → ℂ) (k₀ : Fin N) (hx : x k₀ = 0) (m : Fin M) :
    vofdmSpectrum x (freqFlatIndex m k₀) = 0 := by
  rw [← vofdmSpectrumVec_apply, vofdmSpectrumVec_eq_zero_of_eq_zero x k₀ hx, Pi.zero_apply]

/-- Conventional OFDM specialization (`M = 1`): `vofdmSpectrumVec x k = x k`. -/
theorem vofdmSpectrumVec_one {N : ℕ} [NeZero N] (x : Fin N → Fin 1 → ℂ) (k : Fin N) :
    vofdmSpectrumVec x k = x k := by
  ext m
  have hm : m = 0 := Fin.eq_zero m
  subst hm
  rw [vofdmSpectrumVec_apply_eq]
  simp

/-! ### Section 3: Post-Theorem 1 Fullness Counterexample and Sharp Repair -/

/-- Counterexample to full-spectrum support for `M > 1`: for every `M > 1`, `N ≥ 1`, and
`k : Fin N`, there exists an information vector array `x` for which **every** component `x k n`
is nonzero, yet `vofdmSpectrumVec x k` vanishes at some index `m : Fin M`. -/
theorem counterexample_all_components_nonzero_has_zero_spectrum {M N : ℕ}
    (hM : 1 < M) [NeZero N] (k : Fin N) :
    ∃ x : Fin N → Fin M → ℂ,
      (∀ n : Fin M, x k n ≠ 0) ∧ ∃ m : Fin M, vofdmSpectrumVec x k m = 0 := by
  have : NeZero M := ⟨by omega⟩
  let y : Fin M → ℂ := Pi.single (0 : Fin M) 1
  let x : Fin N → Fin M → ℂ := fun _ ↦ demodulatedVec k (posDFTMatrix M *ᵥ y)
  refine ⟨x, ?_, ⟨1, by omega⟩, ?_⟩
  · intro n
    have hmul : (posDFTMatrix M *ᵥ y) n = ((Real.sqrt M : ℂ)⁻¹) := by
      rw [Matrix.mulVec, dotProduct]
      have hsingle :
          ∑ m : Fin M, posDFTMatrix M n m * y m = posDFTMatrix M n 0 * y 0 :=
        Finset.sum_eq_single (0 : Fin M)
          (fun m _ hm ↦ by simp [y, hm]) (fun h0 ↦ absurd (Finset.mem_univ 0) h0)
      rw [hsingle, posDFTMatrix_eq_inv_sqrt_mul_inv_dftRoot_pow]
      simp [y]
    change demodulatedVec k (posDFTMatrix M *ᵥ y) n ≠ 0
    rw [demodulatedVec_apply, hmul]
    have hsqrt : (Real.sqrt M : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    exact mul_ne_zero (inv_ne_zero hsqrt) (inv_ne_zero (dftRoot_pow_ne_zero (M * N) (n.1 * k.1)))
  · have hy : vofdmSpectrumVec x k = y :=
      vofdmSpectrumVec_demodulated_posDFTMatrix x k y rfl
    rw [hy]
    have hne : (⟨1, by omega⟩ : Fin M) ≠ (0 : Fin M) := by
      intro h
      have hval := congrArg Fin.val h
      simp at hval
    simp [y, hne]

/-- For `M > 1` and `N ≥ 1`, a nonzero information symbol vector `x k` need not have all
components of `vofdmSpectrumVec x k` nonzero. -/
theorem counterexample_nonzero_infoVec_not_full_spectrum {M N : ℕ}
    (hM : 1 < M) [NeZero N] (k : Fin N) :
    ¬ (∀ x : Fin N → Fin M → ℂ, (∃ n : Fin M, x k n ≠ 0) →
      ∀ m : Fin M, vofdmSpectrumVec x k m ≠ 0) := by
  intro hall
  have : NeZero M := ⟨by omega⟩
  obtain ⟨x, hxnz, m, hm0⟩ := counterexample_all_components_nonzero_has_zero_spectrum hM k
  exact hall x ⟨0, hxnz 0⟩ m hm0

/-- Concrete `M = 2, N = 2` witness with all entries of `x 0` nonzero and a vanishing spectrum
component: for `x 0 = ![1, 1]`, both components of `x 0` are nonzero, yet
`vofdmSpectrumVec x 0 1 = 0`. -/
theorem counterexample_M2_N2_spectrum_vanishes :
    let x : Fin 2 → Fin 2 → ℂ := fun j ↦ if j = 0 then ![1, 1] else 0
    (∀ n : Fin 2, x 0 n ≠ 0) ∧ vofdmSpectrumVec x 0 1 = 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro n
    fin_cases n <;> simp
  · rw [vofdmSpectrumVec_apply_eq, Fin.sum_univ_two]
    have hexp : Complex.exp (-(2 * ↑Real.pi * Complex.I) / 2) = -1 := by
      have harg : -(2 * ↑Real.pi * Complex.I) / (2 : ℂ) = -(Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    simp [hexp]

/-- Sharp 1-sparse nonvanishing criterion: if `x k` has a single nonzero component `x k n₀ ≠ 0`
and all other components `x k n` (`n ≠ n₀`) vanish, then every spectrum component
`vofdmSpectrumVec x k m` (`0 ≤ m < M`) is nonzero. -/
theorem vofdmSpectrumVec_apply_ne_zero_of_single_nonzero {M N : ℕ} [NeZero M] [NeZero N]
    (x : Fin N → Fin M → ℂ) (k : Fin N) (n₀ : Fin M)
    (hnz : x k n₀ ≠ 0) (hsingle : ∀ n : Fin M, n ≠ n₀ → x k n = 0) (m : Fin M) :
    vofdmSpectrumVec x k m ≠ 0 := by
  rw [vofdmSpectrumVec_apply_eq]
  have hsum :
      ∑ n : Fin M, (x k n * dftRoot (M * N) ^ (n.1 * k.1)) * dftRoot M ^ (n.1 * m.1) =
        (x k n₀ * dftRoot (M * N) ^ (n₀.1 * k.1)) * dftRoot M ^ (n₀.1 * m.1) := by
    refine Finset.sum_eq_single n₀ ?_ (fun hmem ↦ absurd (Finset.mem_univ n₀) hmem)
    intro n _ hn
    rw [hsingle n hn, zero_mul, zero_mul]
  rw [hsum]
  have hsqrt : (Real.sqrt M : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))).ne'
  exact mul_ne_zero (inv_ne_zero hsqrt)
    (mul_ne_zero (mul_ne_zero hnz (dftRoot_pow_ne_zero (M * N) (n₀.1 * k.1)))
      (dftRoot_pow_ne_zero M (n₀.1 * m.1)))

/-! ### Section 4: Section III Simulation Theoretical Verifications -/

/-- For `M = 4, N = 4`, when the first information symbol vector `x 0` is zero, all 4 evenly
distributed discrete spectrum components at indices `0, 4, 8, 12` vanish. -/
theorem sim_M4_N4_first_zero (x : Fin 4 → Fin 4 → ℂ) (hx : x 0 = 0) (m : Fin 4) :
    vofdmSpectrum x ⟨4 * m.1, by omega⟩ = 0 := by
  have hidx : (⟨4 * m.1, by omega⟩ : Fin (4 * 4)) = freqFlatIndex m 0 := by
    ext
    rw [val_freqFlatIndex]
    simp [Nat.mul_comm]
  rw [hidx]
  exact vofdmSpectrum_freqFlatIndex_eq_zero_of_eq_zero x 0 hx m

/-- Non-vacuity complement for `M = 4, N = 4`: any nonzero information vector `x k` produces a
nonzero spectrum component at some index `4 * m + k`. -/
theorem sim_M4_N4_nonzero_of_ne_zero (x : Fin 4 → Fin 4 → ℂ) {k : Fin 4} (hx : x k ≠ 0) :
    ∃ m : Fin 4, vofdmSpectrum x ⟨4 * m.1 + k.1, by omega⟩ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hy : vofdmSpectrumVec x k = 0 := by
    ext m
    have hidx : freqFlatIndex m k = ⟨4 * m.1 + k.1, by omega⟩ := by
      ext
      rw [val_freqFlatIndex]
      simp [Nat.mul_comm]
    rw [vofdmSpectrumVec_apply, hidx, Pi.zero_apply]
    exact hall m
  exact hx ((vofdmSpectrumVec_eq_zero_iff x k).mp hy)

/-- Joint non-vacuity witness for `M = 4, N = 4`: with `x 0 = 0` and `x k = 1` for `k ≠ 0`, the
four evenly spaced frequencies `0, 4, 8, 12` vanish while the spectrum is nonzero elsewhere. -/
theorem sim_M4_N4_joint_witness :
    let x : Fin 4 → Fin 4 → ℂ := fun k _ ↦ if k = 0 then 0 else 1
    x 0 = 0 ∧ (∀ m : Fin 4, vofdmSpectrum x ⟨4 * m.1, by omega⟩ = 0) ∧
      ∃ idx : Fin 16, vofdmSpectrum x idx ≠ 0 := by
  intro x
  have hx0 : x 0 = 0 := by
    ext n
    simp [x]
  have hx1 : x 1 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [x] at h0
  refine ⟨hx0, sim_M4_N4_first_zero x hx0, ?_⟩
  obtain ⟨m, hm⟩ := sim_M4_N4_nonzero_of_ne_zero x hx1
  exact ⟨⟨4 * m.1 + (1 : Fin 4).1, by omega⟩, hm⟩

/-- For `M = 8, N = 64`, when the first 16 consecutive information symbol vectors `x k`
(`0 ≤ k < 16`) are zero, the corresponding 16 spectrum vectors `vofdmSpectrumVec x k` vanish. -/
theorem sim_M8_N64_first_sixteen_zero (x : Fin 64 → Fin 8 → ℂ)
    (hx : ∀ k : Fin 64, k.1 < 16 → x k = 0) (k : Fin 64) (hk : k.1 < 16) :
    vofdmSpectrumVec x k = 0 :=
  vofdmSpectrumVec_eq_zero_of_eq_zero x k (hx k hk)

/-- Evenly-distributed band vanishing for `M = 8, N = 64`: each of the 8 spectrum blocks of
length 64 vanishes on its first 16 indices `m * 64 + k` (`0 ≤ k < 16`). -/
theorem sim_M8_N64_freqFlatIndex_zero (x : Fin 64 → Fin 8 → ℂ)
    (hx : ∀ k : Fin 64, k.1 < 16 → x k = 0) (m : Fin 8) (k : Fin 64) (hk : k.1 < 16) :
    vofdmSpectrum x (freqFlatIndex m k) = 0 :=
  vofdmSpectrum_freqFlatIndex_eq_zero_of_eq_zero x k (hx k hk) m

end Papers.arxiv_2407_19503
