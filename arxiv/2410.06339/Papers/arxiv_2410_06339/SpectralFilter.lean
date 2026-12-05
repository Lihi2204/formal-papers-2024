module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhan Zhang, Meiyu Zhong, Ravi Tandon,
   Marwan Krunz, "Filtered Randomized Smoothing: A New Defense for Robust Modulation
   Classification", arXiv:2410.06339, https://arxiv.org/abs/2410.06339v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_06339.Defs


/-!
# Spectral Analysis, Discrete Fourier Transform, and Butterworth Low-Pass Filter

This module formalizes the spectral analysis and filtering definitions and results of Zhang,
Zhong, Tandon, and Krunz (`arXiv:2410.06339v1`, Section III):

- `dft` and `idft`: `N`-point Discrete Fourier Transform `X_k = ∑_{n=0}^{N-1} x_n e^{-j 2π k n / N}`
  and its inverse, together with orthogonality, inversion, and Parseval's identity;
- `butterworthGainSq` and `butterworthFreqResponse`: squared magnitude response
  `G²(ω) = G₀² / (1 + (ω / ω_c)^{2m})` of an `m`th-order Butterworth low-pass filter, DC gain,
  `-3 dB` cut-off value, monotonicity in frequency, and sharpness in filter order `m`;
- `iqToComplex`, `complexToIQ`, and `iqSpectralFilter`: linear Butterworth filtering on complex
  and real `IQWindow N` signals, together with its `ℓ₂` operator and Lipschitz constant bound
  `L_lip ≤ |G₀|`;
- `passbandPowerRatio` and `spr_filtered_gt_of_powerRatio_gt`: post-to-pre-filtering power ratio
  `η` and Signal-to-Perturbation Ratio (SPR) improvement under spectral heterogeneity.
-/

namespace Papers.arxiv_2410_06339

open Complex Finset

public section

/-! ### Discrete Fourier Transform and Parseval Identity (Section III) -/

/-- `N`-point Discrete Fourier Transform `X_k = ∑_{n=0}^{N-1} x_n e^{-j 2π k n / N}`
(Section III). -/
@[expose] noncomputable def dft {N : ℕ} (x : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ n : Fin N, x n * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ))

/-- Inverse `N`-point Discrete Fourier Transform
`x_n = (1 / N) ∑_{k=0}^{N-1} X_k e^{j 2π k n / N}`. -/
@[expose] noncomputable def idft {N : ℕ} (X : Fin N → ℂ) (n : Fin N) : ℂ :=
  ((N : ℂ))⁻¹ *
    ∑ k : Fin N, X k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ))

lemma dft_apply {N : ℕ} (x : Fin N → ℂ) (k : Fin N) :
    dft x k =
      ∑ n : Fin N, x n * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) :=
  rfl

lemma idft_apply {N : ℕ} (X : Fin N → ℂ) (n : Fin N) :
    idft X n = ((N : ℂ))⁻¹ *
      ∑ k : Fin N, X k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) :=
  rfl

private lemma dft_root_orthogonality {N : ℕ} [NeZero N] (n m : Fin N) :
    (∑ k : Fin N,
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))) =
      if n = m then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) / (N : ℂ))
  have hterm : ∀ k : Fin N,
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) =
      ζ ^ (k : ℕ) := by
    intro k
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  split_ifs with hnm
  · subst hnm
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · have hζ_pow : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) / (N : ℂ)) =
          ((m : ℤ) - (n : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN]
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcast : (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) = ((q * (N : ℤ) : ℤ) : ℂ) := by
        have hq' : 2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) =
            (q : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by
          calc
            2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ))
                = (2 * Real.pi * Complex.I * ((m : ℂ) - (n : ℂ)) / (N : ℂ)) * (N : ℂ) := by
                    field_simp [hN]
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by rw [hq]
        have hq'' : 2 * Real.pi * Complex.I * (((m : ℂ) - (n : ℂ)) - (q : ℂ) * (N : ℂ)) = 0 := by
          linear_combination hq'
        rcases mul_eq_zero.mp hq'' with h0 | h0
        · exact absurd h0 h2pi
        · push_cast
          exact sub_eq_zero.mp h0
      have hint : (m : ℤ) - (n : ℤ) = q * (N : ℤ) := Int.cast_injective hcast
      have hlt1 : -(N : ℤ) < (m : ℤ) - (n : ℤ) := by omega
      have hlt2 : (m : ℤ) - (n : ℤ) < (N : ℤ) := by omega
      have hq0 : q = 0 := by nlinarith
      subst hq0
      simp only [zero_mul, sub_eq_zero] at hint
      exact hnm (Fin.ext (Int.ofNat_inj.mp hint.symm))
    have hgeom := geom_sum_mul ζ N
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- DFT inversion formula `idft (dft x) = x`. -/
theorem idft_dft {N : ℕ} [NeZero N] (x : Fin N → ℂ) : idft (dft x) = x := by
  ext m
  simp only [idft_apply, dft_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ n : Fin N,
      (∑ k : Fin N,
        x n * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))) =
      x n * (if n = m then (N : ℂ) else 0) := by
    intro n
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    convert dft_root_orthogonality n m using 2
    ring_nf
  simp_rw [hinner, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN]

/-- Parseval's identity for the `N`-point DFT: `∑_k ‖X_k‖² = N ∑_n ‖x_n‖²` (Section III). -/
theorem dft_norm_sq_sum {N : ℕ} [NeZero N] (x : Fin N → ℂ) :
    ∑ k : Fin N, ‖dft x k‖ ^ 2 = (N : ℝ) * ∑ n : Fin N, ‖x n‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, hnorm, dft_apply,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hconj_exp : ∀ (k n : Fin N),
      starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) := by
    intro k n
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      conj_natCast]
    ring
  have hswap : ∀ n : Fin N,
      (∑ k : Fin N, ∑ m : Fin N,
        x n * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) *
          (starRingEnd ℂ (x m) *
            starRingEnd ℂ
              (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))))) =
      ∑ m : Fin N,
        x n * starRingEnd ℂ (x m) *
          ∑ k : Fin N,
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) := by
    intro n
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hconj_exp]
    ring
  have hswap' : ∀ n : Fin N,
      (∑ m : Fin N, ∑ k : Fin N,
        x m * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) *
          (starRingEnd ℂ (x n) *
            starRingEnd ℂ
              (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ))))) =
      ∑ m : Fin N,
        x m * starRingEnd ℂ (x n) * (if n = m then (N : ℂ) else 0) := by
    intro n
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : (∑ k : Fin N,
        x m * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) *
          (starRingEnd ℂ (x n) *
            starRingEnd ℂ
              (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ))))) =
        x m * starRingEnd ℂ (x n) *
          ∑ k : Fin N,
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (N : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hconj_exp]
      ring
    rw [h1]
    congr 1
    convert dft_root_orthogonality m n using 2
    simp only [eq_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm, hswap']
  have hdiag :
      (∑ m : Fin N, x m * starRingEnd ℂ (x n) * (if n = m then (N : ℂ) else 0)) =
        (N : ℂ) * (x n * starRingEnd ℂ (x n)) := by
    have : ∀ m : Fin N,
        x m * starRingEnd ℂ (x n) * (if n = m then (N : ℂ) else 0) =
          if n = m then x m * starRingEnd ℂ (x n) * (N : ℂ) else 0 := by
      intro m
      split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  exact hdiag

/-! ### Butterworth Low-Pass Filter (Section III-A) -/

/-- Squared magnitude frequency response `G²(ω) = G₀² / (1 + (ω / ω_c)^{2m})` of an `m`th-order
Butterworth low-pass filter with DC gain `G₀` and cut-off frequency `ω_c` (Section III-A). -/
@[expose] noncomputable def butterworthGainSq (G₀ ωc : ℝ) (m : ℕ) (ω : ℝ) : ℝ :=
  G₀ ^ 2 / (1 + (ω / ωc) ^ (2 * m))

lemma butterworthGainSq_apply (G₀ ωc : ℝ) (m : ℕ) (ω : ℝ) :
    butterworthGainSq G₀ ωc m ω = G₀ ^ 2 / (1 + (ω / ωc) ^ (2 * m)) := rfl

lemma butterworthGainSq_nonneg (G₀ ωc : ℝ) (m : ℕ) (ω : ℝ) :
    0 ≤ butterworthGainSq G₀ ωc m ω := by
  rw [butterworthGainSq_apply]
  have hpow : 0 ≤ (ω / ωc) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have hden : 0 ≤ 1 + (ω / ωc) ^ (2 * m) := by linarith
  exact div_nonneg (sq_nonneg G₀) hden

/-- At zero frequency `ω = 0`, an `m`th-order (`m ≥ 1`) Butterworth filter achieves DC gain `G₀²`
(Section III-A). -/
theorem butterworthGainSq_zero (G₀ ωc : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    butterworthGainSq G₀ ωc m 0 = G₀ ^ 2 := by
  have h2m : 2 * m ≠ 0 := by omega
  simp [butterworthGainSq_apply, zero_pow h2m]

/-- At the cut-off frequency `ω = ω_c` (`ω_c ≠ 0`), `G²(ω_c) = G₀² / 2` (`-3 dB` attenuation). -/
theorem butterworthGainSq_cutoff (G₀ : ℝ) {ωc : ℝ} (hωc : ωc ≠ 0) (m : ℕ) :
    butterworthGainSq G₀ ωc m ωc = G₀ ^ 2 / 2 := by
  rw [butterworthGainSq_apply, div_self hωc, one_pow]
  norm_num

/-- Passband gain bound `G²(ω) ≤ G₀²` for all frequencies `ω`. -/
theorem butterworthGainSq_le_dc (G₀ ωc : ℝ) (m : ℕ) (ω : ℝ) :
    butterworthGainSq G₀ ωc m ω ≤ G₀ ^ 2 := by
  rw [butterworthGainSq_apply]
  have hpow : 0 ≤ (ω / ωc) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have hden : 1 ≤ 1 + (ω / ωc) ^ (2 * m) := by linarith
  exact div_le_self (sq_nonneg G₀) hden

/-- Monotonicity of the Butterworth low-pass response: for `0 ≤ ω₁ ≤ ω₂` and `ω_c > 0`,
`G²(ω₂) ≤ G²(ω₁)` (Section III-A). -/
theorem butterworthGainSq_antitone (G₀ : ℝ) {ωc : ℝ} (hωc : 0 < ωc) (m : ℕ)
    {ω₁ ω₂ : ℝ} (hω₁ : 0 ≤ ω₁) (h12 : ω₁ ≤ ω₂) :
    butterworthGainSq G₀ ωc m ω₂ ≤ butterworthGainSq G₀ ωc m ω₁ := by
  simp only [butterworthGainSq_apply]
  have hpow1 : 0 ≤ (ω₁ / ωc) ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  have hden : 0 < 1 + (ω₁ / ωc) ^ (2 * m) := by linarith
  have hdiv : ω₁ / ωc ≤ ω₂ / ωc := div_le_div_of_nonneg_right h12 (le_of_lt hωc)
  have hpow_le : (ω₁ / ωc) ^ (2 * m) ≤ (ω₂ / ωc) ^ (2 * m) :=
    pow_le_pow_left₀ (div_nonneg hω₁ (le_of_lt hωc)) hdiv (2 * m)
  exact div_le_div_of_nonneg_left (sq_nonneg G₀) hden (add_le_add_right hpow_le 1)

/-- Increasing filter order `m` flattens the passband (`0 ≤ ω < ω_c`, Section III-A). -/
theorem butterworthGainSq_mono_order_passband (G₀ : ℝ) {ωc : ℝ} (hωc : 0 < ωc)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω < ωc) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    butterworthGainSq G₀ ωc m₁ ω ≤ butterworthGainSq G₀ ωc m₂ ω := by
  simp only [butterworthGainSq_apply]
  have hr0 : 0 ≤ ω / ωc := div_nonneg hω0 (le_of_lt hωc)
  have hr1 : ω / ωc ≤ 1 := (div_le_one hωc).mpr (le_of_lt hω)
  have hpow2 : 0 ≤ (ω / ωc) ^ (2 * m₂) := pow_nonneg hr0 _
  have hden : 0 < 1 + (ω / ωc) ^ (2 * m₂) := by linarith
  have hpow_le : (ω / ωc) ^ (2 * m₂) ≤ (ω / ωc) ^ (2 * m₁) :=
    pow_le_pow_of_le_one hr0 hr1 (by omega)
  exact div_le_div_of_nonneg_left (sq_nonneg G₀) hden (add_le_add_right hpow_le 1)

/-- Increasing filter order `m` sharpens stopband attenuation (`ω_c < ω`, Section III-A). -/
theorem butterworthGainSq_antitone_order_stopband (G₀ : ℝ) {ωc : ℝ} (hωc : 0 < ωc)
    {ω : ℝ} (hω : ωc < ω) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    butterworthGainSq G₀ ωc m₂ ω ≤ butterworthGainSq G₀ ωc m₁ ω := by
  simp only [butterworthGainSq_apply]
  have hr1 : 1 ≤ ω / ωc := (one_le_div hωc).mpr (le_of_lt hω)
  have hr0 : 0 ≤ ω / ωc := le_trans zero_le_one hr1
  have hpow1 : 0 ≤ (ω / ωc) ^ (2 * m₁) := pow_nonneg hr0 _
  have hden : 0 < 1 + (ω / ωc) ^ (2 * m₁) := by linarith
  have hpow_le : (ω / ωc) ^ (2 * m₁) ≤ (ω / ωc) ^ (2 * m₂) :=
    pow_le_pow_right₀ hr1 (by omega)
  exact div_le_div_of_nonneg_left (sq_nonneg G₀) hden (add_le_add_right hpow_le 1)

/-! ### Discrete Frequency-Domain Butterworth Filter on I/Q Windows -/

/-- Discrete Butterworth low-pass filter on complex `N`-point signals via DFT spectral
multiplication `X_k ↦ H_k X_k`. -/
@[expose] noncomputable def complexSpectralFilter {N : ℕ} (H : Fin N → ℂ)
    (x : Fin N → ℂ) : Fin N → ℂ :=
  idft (fun k => H k * dft x k)

lemma complexSpectralFilter_norm_sq_sum_le {N : ℕ} [NeZero N] (H : Fin N → ℂ)
    {M : ℝ} (hH : ∀ k : Fin N, ‖H k‖ ≤ M) (x : Fin N → ℂ) :
    ∑ n : Fin N, ‖complexSpectralFilter H x n‖ ^ 2 ≤ M ^ 2 * ∑ n : Fin N, ‖x n‖ ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hdft_out : dft (complexSpectralFilter H x) = fun k => H k * dft x k := by
    have hinv : idft (dft (complexSpectralFilter H x)) =
        idft (fun k => H k * dft x k) := by
      rw [idft_dft]
      rfl
    have hinj : Function.Injective (@idft N) := by
      intro A B hAB
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hmul : ∀ C : Fin N → ℂ, dft (idft C) = C := by
        intro C
        ext j
        simp only [dft_apply, idft_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hterm : ∀ r : Fin N,
            (∑ n : Fin N,
              ((N : ℂ))⁻¹ * (C r *
                Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) / (N : ℂ))) *
                Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (n : ℂ) / (N : ℂ))) =
            ((N : ℂ))⁻¹ * C r * (if j = r then (N : ℂ) else 0) := by
          intro r
          have h1' : ∀ n : Fin N,
              ((N : ℂ))⁻¹ * (C r *
                Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (n : ℂ) / (N : ℂ))) *
                Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (n : ℂ) / (N : ℂ)) =
              ((N : ℂ))⁻¹ * C r *
                (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / (N : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (r : ℂ) / (N : ℂ))) := by
            intro n
            ring_nf
          simp_rw [h1', ← Finset.mul_sum]
          rw [dft_root_orthogonality]
        simp_rw [hterm, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        field_simp [hN_ne]
      rw [← hmul A, ← hmul B, hAB]
    exact hinj hinv
  have h1 := dft_norm_sq_sum (complexSpectralFilter H x)
  rw [hdft_out] at h1
  have h2 : ∑ k : Fin N, ‖H k * dft x k‖ ^ 2 ≤ M ^ 2 * ∑ k : Fin N, ‖dft x k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hH k) 2) (sq_nonneg _)
  rw [dft_norm_sq_sum x] at h2
  nlinarith

/-- Embed a real I/Q window `x ∈ ℝ^(2 × W)` into `Fin W → ℂ` via `x(0, n) + j x(1, n)`
(Section III). -/
@[expose] noncomputable def iqToComplex {W : ℕ} (x : IQWindow W) (n : Fin W) : ℂ :=
  ⟨x (0, n), x (1, n)⟩

/-- Project a complex signal `z : Fin W → ℂ` back into `IQWindow W` via `(Re z_n, Im z_n)`. -/
@[expose] noncomputable def complexToIQ {W : ℕ} (z : Fin W → ℂ) : IQWindow W :=
  WithLp.toLp 2 fun p : Fin 2 × Fin W => if p.1 = 0 then (z p.2).re else (z p.2).im

lemma complexToIQ_iqToComplex {W : ℕ} (x : IQWindow W) :
    complexToIQ (iqToComplex x) = x := by
  ext ⟨i, n⟩
  fin_cases i <;> simp [complexToIQ, iqToComplex]

lemma norm_sq_iqToComplex {W : ℕ} (x : IQWindow W) :
    ∑ n : Fin W, ‖iqToComplex x n‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h2 : (∑ p : Fin 2 × Fin W, ‖x p‖ ^ 2) =
      ∑ n : Fin W, (x (0, n) ^ 2 + x (1, n) ^ 2) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  rw [h2]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [iqToComplex, sq]

lemma norm_sq_complexToIQ {W : ℕ} (z : Fin W → ℂ) :
    ‖complexToIQ z‖ ^ 2 = ∑ n : Fin W, ‖z n‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [complexToIQ, Real.norm_eq_abs, sq]

/-- Discrete spectral filter acting on `IQWindow W` via complex I/Q representation. -/
@[expose] noncomputable def iqSpectralFilter {W : ℕ} (H : Fin W → ℂ)
    (x : IQWindow W) : IQWindow W :=
  complexToIQ (complexSpectralFilter H (iqToComplex x))

lemma iqSpectralFilter_sub {W : ℕ} (H : Fin W → ℂ) (x x' : IQWindow W) :
    iqSpectralFilter H x - iqSpectralFilter H x' = iqSpectralFilter H (x - x') := by
  ext ⟨i, n⟩
  have hlin : complexSpectralFilter H (iqToComplex x) - complexSpectralFilter H (iqToComplex x') =
      complexSpectralFilter H (iqToComplex (x - x')) := by
    ext m
    simp only [Pi.sub_apply, complexSpectralFilter, idft_apply, dft_apply, iqToComplex]
    have hdft_sub : ∀ k : Fin W,
        (∑ r : Fin W, (⟨x (0, r), x (1, r)⟩ : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (W : ℂ))) -
          (∑ r : Fin W, (⟨x' (0, r), x' (1, r)⟩ : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (W : ℂ))) =
        ∑ r : Fin W, (⟨(x - x') (0, r), (x - x') (1, r)⟩ : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (W : ℂ)) := by
      intro k
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmk : (⟨x (0, r), x (1, r)⟩ : ℂ) - ⟨x' (0, r), x' (1, r)⟩ =
          ⟨(x - x') (0, r), (x - x') (1, r)⟩ := by
        apply Complex.ext <;> simp
      rw [← sub_mul, hmk]
    calc
      ((W : ℂ))⁻¹ * (∑ k : Fin W, H k * (∑ r : Fin W, (⟨x (0, r), x (1, r)⟩ : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (W : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (W : ℂ))) -
        ((W : ℂ))⁻¹ * (∑ k : Fin W, H k * (∑ r : Fin W, (⟨x' (0, r), x' (1, r)⟩ : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (W : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (W : ℂ)))
          = ((W : ℂ))⁻¹ * ∑ k : Fin W,
              H k * ((∑ r : Fin W, (⟨x (0, r), x (1, r)⟩ : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (W : ℂ))) -
              (∑ r : Fin W, (⟨x' (0, r), x' (1, r)⟩ : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (W : ℂ)))) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (W : ℂ)) := by
                rw [← mul_sub, ← Finset.sum_sub_distrib]
                congr 1
                refine Finset.sum_congr rfl fun k _ => ?_
                ring
      _ = ((W : ℂ))⁻¹ * ∑ k : Fin W,
            H k * (∑ r : Fin W, (⟨(x - x') (0, r), (x - x') (1, r)⟩ : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (W : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (W : ℂ)) := by
              simp_rw [hdft_sub]
  have hcomp := congr_fun hlin n
  simp only [Pi.sub_apply] at hcomp
  fin_cases i <;> simp [iqSpectralFilter, complexToIQ, ← hcomp]

/-- Canonical discrete Butterworth low-pass frequency response
`H_k = G₀ / √(1 + (k / k_c)^{2m})` matching `|H_k|² = G²(k)` (Section III-A). -/
@[expose] noncomputable def butterworthFreqResponse (G₀ kc : ℝ) (m : ℕ) {W : ℕ} (k : Fin W) : ℂ :=
  ((G₀ / Real.sqrt (1 + ((k : ℝ) / kc) ^ (2 * m)) : ℝ) : ℂ)

lemma norm_butterworthFreqResponse_le (G₀ kc : ℝ) (m : ℕ) {W : ℕ} (k : Fin W) :
    ‖butterworthFreqResponse G₀ kc m k‖ ≤ |G₀| := by
  rw [butterworthFreqResponse, Complex.norm_real, Real.norm_eq_abs, abs_div]
  have hpow : 0 ≤ ((k : ℝ) / kc) ^ (2 * m) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) m
  have hge1 : 1 ≤ 1 + ((k : ℝ) / kc) ^ (2 * m) := by linarith
  have hsqrt : 1 ≤ Real.sqrt (1 + ((k : ℝ) / kc) ^ (2 * m)) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hge1
  rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hsqrt)]
  exact div_le_self (abs_nonneg G₀) hsqrt

/-- The discrete Butterworth low-pass filter on `IQWindow W` is `|G₀|`-Lipschitz in `ℓ₂`. -/
theorem lipschitzWith_butterworthFilter (G₀ kc : ℝ) (m : ℕ) {W : ℕ} [NeZero W] :
    LipschitzWith (Real.toNNReal |G₀|)
      (iqSpectralFilter (butterworthFreqResponse G₀ kc m (W := W))) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x x'
  rw [iqSpectralFilter_sub, Real.coe_toNNReal _ (abs_nonneg G₀)]
  have hsq : ‖iqSpectralFilter (butterworthFreqResponse G₀ kc m) (x - x')‖ ^ 2 ≤
      (|G₀| * ‖x - x'‖) ^ 2 := by
    rw [iqSpectralFilter, norm_sq_complexToIQ, mul_pow, ← norm_sq_iqToComplex]
    exact complexSpectralFilter_norm_sq_sum_le
      (butterworthFreqResponse G₀ kc m)
      (norm_butterworthFreqResponse_le G₀ kc m) (iqToComplex (x - x'))
  have hprod : 0 ≤ |G₀| * ‖x - x'‖ := mul_nonneg (abs_nonneg G₀) (norm_nonneg (x - x'))
  nlinarith [norm_nonneg (iqSpectralFilter (butterworthFreqResponse G₀ kc m) (x - x'))]

/-! ### Passband Power Ratio `η` and Filtered SPR Improvement (Section III-B) -/

/-- Post-to-pre-filtering power ratio `η(x) = E(f_filter(x)) / E(x)` (Section III-B). -/
@[expose] noncomputable def passbandPowerRatio {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (f_filter : E → F) (x : E) : ℝ :=
  signalEnergy (f_filter x) / signalEnergy x

lemma spr_filtered_eq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f_filter : E → F) {x δ : E} (hx : x ≠ 0) (hδ : δ ≠ 0)
    (hfδ : f_filter δ ≠ 0) :
    signalToPerturbationRatio (f_filter x) (f_filter δ) =
      (passbandPowerRatio f_filter x / passbandPowerRatio f_filter δ) *
        signalToPerturbationRatio x δ := by
  have hEx : signalEnergy x ≠ 0 := mt (signalEnergy_eq_zero_iff x).mp hx
  have hEδ : signalEnergy δ ≠ 0 := mt (signalEnergy_eq_zero_iff δ).mp hδ
  have hEfδ : signalEnergy (f_filter δ) ≠ 0 := mt (signalEnergy_eq_zero_iff _).mp hfδ
  simp only [signalToPerturbationRatio_apply, passbandPowerRatio]
  field_simp [hEx, hEδ, hEfδ]

/-- Under spectral heterogeneity (`η_be > η_pe > 0`), low-pass filtering strictly increases the
Signal-to-Perturbation Ratio `SPR(f_filter(x), f_filter(δ)) > SPR(x, δ)` (Section III-B). -/
theorem spr_filtered_gt_of_powerRatio_gt {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (f_filter : E → F) {x δ : E} (hx : x ≠ 0) (hδ : δ ≠ 0)
    (hfδ : f_filter δ ≠ 0)
    (hη_pos : 0 < passbandPowerRatio f_filter δ)
    (hη_gt : passbandPowerRatio f_filter δ < passbandPowerRatio f_filter x) :
    signalToPerturbationRatio x δ <
      signalToPerturbationRatio (f_filter x) (f_filter δ) := by
  rw [spr_filtered_eq f_filter hx hδ hfδ]
  have hratio : 1 < passbandPowerRatio f_filter x / passbandPowerRatio f_filter δ :=
    (one_lt_div hη_pos).mpr hη_gt
  have hspr_pos : 0 < signalToPerturbationRatio x δ := by
    rw [signalToPerturbationRatio_apply]
    exact div_pos (lt_of_le_of_ne (signalEnergy_nonneg x)
        (Ne.symm (mt (signalEnergy_eq_zero_iff x).mp hx)))
      (lt_of_le_of_ne (signalEnergy_nonneg δ)
        (Ne.symm (mt (signalEnergy_eq_zero_iff δ).mp hδ)))
  nlinarith

end

end Papers.arxiv_2410_06339
