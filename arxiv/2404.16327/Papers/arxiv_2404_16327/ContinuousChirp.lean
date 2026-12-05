module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Du, Yi Jiang, "Generalized Step-Chirp
   Sequences With Flexible Bandwidth", arXiv:2404.16327 (v1), https://arxiv.org/abs/2404.16327v1,
   DOI: https://doi.org/10.1109/ISIT57864.2024.10619148. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BernsteinSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_16327.Preliminaries

/-!
# Continuous Step-Chirp Signal, Sampling Phase, Sinc-Sum Spectrum, and Theorem 1

This module formalizes Section III-A of Cheng Du and Yi Jiang,
*Generalized Step-Chirp Sequences With Flexible Bandwidth* (`arXiv:2404.16327v1`, lines 229–315),
reusing canonical `Real.sincPi` (`PaperLib.Analysis.BernsteinSpace.Basic`) and
`InformationTheory.sequenceEnergy` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_16327.norm_stepChirpSignal`, `stepFreq_eq_of_mem_Ico_int`,
  `integral_stepFreq_nat`, `integral_stepFreq_nat_add_substep`: piecewise-constant frequency
  and exact Lebesgue phase integration (Eqs. (9)–(10) and Fig. 2).
* `Papers.arxiv_2404_16327.samplePhase_eq`, `samplePhase_eq_gsc`,
  `chirpSlope_eq_of_sampling_params`, `sampleCount_eq_chirpSlope_mul_sq_div`,
  `one_div_le_gamma`: oversampling relations and closed-form sampled phases (Eqs. (11)–(15)).
* `Papers.arxiv_2404_16327.integral_exp_unit_eq_sincPi`,
  `Papers.arxiv_2404_16327.stepChirpFourier_eq_sum_sinc`: exact finite-duration continuous
  Fourier transform as a weighted sum of $T$ frequency-shifted `Real.sincPi` terms (Eq. (16)).
* `Papers.arxiv_2404_16327.digitalPassbandLow_eq`,
  `Papers.arxiv_2404_16327.digitalPassbandHigh_eq`,
  `Papers.arxiv_2404_16327.digitalPassband_image_eq`: scaling of the analog passband
  $[f_0, f_1]$ to the digital passband $[\omega_0, \omega_0 + 2\pi\gamma]$ (Eq. (17)).
* `Papers.arxiv_2404_16327.gscSeq_eq_sampled_stepChirpSignal`,
  `Papers.arxiv_2404_16327.isConstantModulus_gscSeq`,
  `Papers.arxiv_2404_16327.sequenceEnergy_gscSeq`,
  `Papers.arxiv_2404_16327.gsc_theorem`: full formalization of Theorem 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_16327

open MeasureTheory intervalIntegral PaperLib.InformationTheory

/-! ### Step Frequency and Continuous Step-Chirp Signal -/

/-- On each integer unit interval $[i, i + 1)$ ($i \in \mathbb{Z}$), the step frequency takes the
constant value $a(i + b)$. -/
theorem stepFreq_eq_of_mem_Ico_int (a b : ℝ) (i : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ico (i : ℝ) ((i : ℝ) + 1)) :
    stepFreq a b t = a * ((i : ℝ) + b) := by
  have hfl : ⌊t⌋ = i := Int.floor_eq_iff.mpr ⟨ht.1, ht.2⟩
  simp [stepFreq_def, hfl]

/-- On each natural unit interval $[i, i + 1)$ ($i \in \mathbb{N}$), the step frequency takes the
constant value $a(i + b)$. -/
theorem stepFreq_eq_of_mem_Ico_nat (a b : ℝ) (i : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ico (i : ℝ) ((i : ℝ) + 1)) :
    stepFreq a b t = a * ((i : ℝ) + b) := by
  have ht' : t ∈ Set.Ico ((i : ℤ) : ℝ) (((i : ℤ) : ℝ) + 1) := by simpa using ht
  simpa using stepFreq_eq_of_mem_Ico_int a b (i : ℤ) ht'

/-- For the Fig. 2 parameters $a = 1, b = 1/2$, the step frequency on $[i, i + 1)$ equals the
midpoint frequency $i + 1/2$. -/
theorem stepFreq_one_half_eq_of_mem_Ico (i : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ico (i : ℝ) ((i : ℝ) + 1)) :
    stepFreq 1 (1 / 2) t = (i : ℝ) + 1 / 2 := by
  rw [stepFreq_eq_of_mem_Ico_int 1 (1 / 2) i ht, one_mul]

/-- At the midpoint $t = i + 1/2$, `stepFreq 1 (1 / 2)` matches the linear frequency ramp $t$. -/
theorem stepFreq_one_half_midpoint (i : ℤ) :
    stepFreq 1 (1 / 2) ((i : ℝ) + 1 / 2) = (i : ℝ) + 1 / 2 := by
  apply stepFreq_one_half_eq_of_mem_Ico i
  constructor <;> linarith

/-- The continuous-time step-chirp waveform has unit modulus at all times $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem norm_stepChirpSignal (a b t : ℝ) : ‖stepChirpSignal a b t‖ = 1 := by
  rw [stepChirpSignal_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (stepChirpPhase a b t)

/-! ### Exact Phase Integral and Sampling Identities -/

private theorem stepFreq_ae_eq_const_on_substep (a b : ℝ) (i : ℤ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ τ ∂volume, τ ∈ Set.uIoc (i : ℝ) ((i : ℝ) + u) →
      stepFreq a b τ = a * ((i : ℝ) + b) := by
  have hne : ∀ᵐ τ ∂volume, τ ≠ (i : ℝ) + u := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with τ hτ_ne hτ_mem
  have hle : (i : ℝ) ≤ (i : ℝ) + u := by linarith [hu.1]
  rw [Set.uIoc_of_le hle] at hτ_mem
  have hlt : τ < (i : ℝ) + u := lt_of_le_of_ne hτ_mem.2 hτ_ne
  apply stepFreq_eq_of_mem_Ico_int a b i
  refine ⟨le_of_lt hτ_mem.1, ?_⟩
  linarith [hu.2]

theorem intervalIntegrable_stepFreq_int_add_substep (a b : ℝ) (i : ℤ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (stepFreq a b) volume (i : ℝ) ((i : ℝ) + u) := by
  have hconst :
      IntervalIntegrable (fun _ : ℝ => a * ((i : ℝ) + b)) volume (i : ℝ) ((i : ℝ) + u) :=
    intervalIntegrable_const
  apply hconst.congr_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [stepFreq_ae_eq_const_on_substep a b i hu] with τ hτ hmem
  exact (hτ hmem).symm

theorem integral_stepFreq_int_add_substep (a b : ℝ) (i : ℤ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ τ in (i : ℝ)..((i : ℝ) + u), stepFreq a b τ) = a * ((i : ℝ) + b) * u := by
  have hcongr :
      (∫ τ in (i : ℝ)..((i : ℝ) + u), stepFreq a b τ) =
        ∫ τ in (i : ℝ)..((i : ℝ) + u), a * ((i : ℝ) + b) :=
    integral_congr_ae (stepFreq_ae_eq_const_on_substep a b i hu)
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem integral_stepFreq_one_half_unit (i : ℤ) :
    (∫ t in (i : ℝ)..((i : ℝ) + 1), stepFreq 1 (1 / 2) t) = (i : ℝ) + 1 / 2 := by
  have hu : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := integral_stepFreq_int_add_substep 1 (1 / 2) i hu
  linarith

theorem integral_stepFreq_one_half_eq_integral_id (i : ℤ) :
    (∫ t in (i : ℝ)..((i : ℝ) + 1), stepFreq 1 (1 / 2) t) =
      ∫ t in (i : ℝ)..((i : ℝ) + 1), t := by
  rw [integral_stepFreq_one_half_unit, integral_id]
  ring

theorem intervalIntegrable_stepFreq_add_substep (a b : ℝ) (k : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (stepFreq a b) volume (k : ℝ) ((k : ℝ) + u) := by
  simpa using intervalIntegrable_stepFreq_int_add_substep a b (k : ℤ) hu

theorem integral_stepFreq_add_substep (a b : ℝ) (k : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ τ in (k : ℝ)..((k : ℝ) + u), stepFreq a b τ) = a * ((k : ℝ) + b) * u := by
  simpa using integral_stepFreq_int_add_substep a b (k : ℤ) hu

theorem intervalIntegrable_stepFreq_nat (a b : ℝ) (k : ℕ) :
    IntervalIntegrable (stepFreq a b) volume 0 (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hstep := intervalIntegrable_stepFreq_add_substep a b k hu
    push_cast
    exact ih.trans hstep

/-- Exact closed-form integral of `stepFreq a b` over $[0, k]$ for $k \in \mathbb{N}$:
$\int_0^k f(\tau)\,d\tau = \frac{a k (k - 1 + 2b)}{2}$. -/
theorem integral_stepFreq_nat (a b : ℝ) (k : ℕ) :
    (∫ τ in (0 : ℝ)..(k : ℝ), stepFreq a b τ) =
      a * (k : ℝ) * ((k : ℝ) - 1 + 2 * b) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hint1 := intervalIntegrable_stepFreq_nat a b k
    have hint2 := intervalIntegrable_stepFreq_add_substep a b k hu
    push_cast
    rw [← integral_add_adjacent_intervals hint1 hint2, ih,
      integral_stepFreq_add_substep a b k hu]
    ring

/-- Exact closed-form integral of `stepFreq a b` over $[0, k + u]$ for $k \in \mathbb{N}$ and
$u \in [0, 1]$. -/
theorem integral_stepFreq_nat_add_substep (a b : ℝ) (k : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ τ in (0 : ℝ)..((k : ℝ) + u), stepFreq a b τ) =
      a * (k : ℝ) * ((k : ℝ) - 1 + 2 * b) / 2 + a * ((k : ℝ) + b) * u := by
  have hint1 := intervalIntegrable_stepFreq_nat a b k
  have hint2 := intervalIntegrable_stepFreq_add_substep a b k hu
  rw [← integral_add_adjacent_intervals hint1 hint2, integral_stepFreq_nat a b k,
    integral_stepFreq_add_substep a b k hu]

private lemma sampleIndex_eq_div_mul_add_mod (m n : ℕ) :
    n = (n / m) * m + n % m := by
  rw [mul_comm, Nat.div_add_mod]

theorem sampleTime_eq_div_add_mod_div {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (n : ℝ) / (m : ℝ) = ((n / m : ℕ) : ℝ) + ((n % m : ℕ) : ℝ) / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn : (n : ℝ) = ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) := by
    exact_mod_cast sampleIndex_eq_div_mul_add_mod m n
  rw [hn, add_div, mul_div_cancel_right₀ _ hm_ne]

theorem sampleSubTime_mem_Ico {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ((n % m : ℕ) : ℝ) / (m : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos), ?_⟩
  rw [div_lt_iff₀ hm_pos, one_mul]
  exact_mod_cast Nat.mod_lt n hm

theorem stepChirpSignal_sample (a b : ℝ) (m n : ℕ) :
    stepChirpSignal a b ((n : ℝ) / (m : ℝ)) =
      Complex.exp (Complex.I * (samplePhase a b m n : ℂ)) := by
  rw [stepChirpSignal_def, samplePhase_def]

/-- Closed-form sampled step-chirp phase (Eq. (14)):
$\phi_n = 2\pi \frac{a k (k - 1 + 2b)}{2} + 2\pi \frac{a (k + b) l}{m}$. -/
theorem samplePhase_eq (a b : ℝ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    samplePhase a b m n =
      2 * Real.pi * (a * ((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) - 1 + 2 * b) / 2) +
        2 * Real.pi * (a * (((n / m : ℕ) : ℝ) + b) * ((n % m : ℕ) : ℝ) / (m : ℝ)) := by
  have hu_Ico := sampleSubTime_mem_Ico hm n
  have hu_Icc : ((n % m : ℕ) : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hu_Ico.1, le_of_lt hu_Ico.2⟩
  rw [samplePhase_def, stepChirpPhase_def, sampleTime_eq_div_add_mod_div hm n,
    integral_stepFreq_nat_add_substep a b (n / m) hu_Icc]
  ring

/-- Under $m = a T / \gamma$ and $N = m T$ (Eq. (12)), we have $a = m^2 \gamma / N$. -/
theorem chirpSlope_eq_of_sampling_params {a T γ : ℝ} {m N : ℕ}
    (hγ : 0 < γ) (hN : 0 < N)
    (hm : (m : ℝ) = a * T / γ) (hNmT : (N : ℝ) = (m : ℝ) * T) :
    a = (m : ℝ) ^ 2 * γ / (N : ℝ) := by
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hmγ : (m : ℝ) * γ = a * T := by rw [hm, div_mul_cancel₀ _ hγ_ne]
  rw [eq_div_iff hN_ne, hNmT]
  calc
    a * ((m : ℝ) * T) = (m : ℝ) * (a * T) := by ring
    _ = (m : ℝ) * ((m : ℝ) * γ) := by rw [← hmγ]
    _ = (m : ℝ) ^ 2 * γ := by ring

theorem sampleCount_eq_chirpSlope_mul_sq_div {a T γ : ℝ} {m : ℕ}
    (hm : (m : ℝ) = a * T / γ) :
    (m : ℝ) * T = a * T ^ 2 / γ := by
  rw [hm]; ring

theorem chirpSlope_mul_sq_div_eq_sq_mul_div {a T γ : ℝ} {m : ℕ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hm : (m : ℝ) = a * T / γ) :
    a * T ^ 2 / γ = (m : ℝ) ^ 2 * γ / a := by
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  rw [hm]; field_simp

/-- When $a T^2 \ge 1$ and $N = a T^2 / \gamma$ with $N > 0$, we have $\gamma \ge 1 / N$. -/
theorem one_div_le_gamma {a T γ : ℝ} {N : ℕ}
    (hN : 0 < N) (hNyq : 1 ≤ a * T ^ 2) (hN_eq : (N : ℝ) = a * T ^ 2 / γ) :
    1 / (N : ℝ) ≤ γ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hγ_ne : γ ≠ 0 := by
    intro h0; rw [h0, div_zero] at hN_eq; linarith
  rw [div_le_iff₀ hN_pos]
  have hNγ : γ * (N : ℝ) = a * T ^ 2 := by
    rw [hN_eq, mul_comm, div_mul_cancel₀ _ hγ_ne]
  linarith

/-- Substituting $a = m^2 \gamma / N$ yields Eq. (15):
$\phi_n = \frac{2\pi}{N} m \gamma \left(\frac{k(k - 1)}{2} m + k l + b n\right)$. -/
theorem samplePhase_eq_gsc (b γ : ℝ) (N : ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    samplePhase ((m : ℝ) ^ 2 * γ / (N : ℝ)) b m n =
      (2 * Real.pi / (N : ℝ)) * (m : ℝ) * γ *
        ((((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) - 1) / 2) * (m : ℝ) +
          ((n / m : ℕ) : ℝ) * ((n % m : ℕ) : ℝ) + b * (n : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn : (n : ℝ) = ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) := by
    exact_mod_cast sampleIndex_eq_div_mul_add_mod m n
  rw [samplePhase_eq ((m : ℝ) ^ 2 * γ / (N : ℝ)) b hm n, hn]
  have hcancel :
      ((m : ℝ) ^ 2 * γ / (N : ℝ)) * (((n / m : ℕ) : ℝ) + b) * ((n % m : ℕ) : ℝ) / (m : ℝ) =
        ((m : ℝ) * γ / (N : ℝ)) * (((n / m : ℕ) : ℝ) + b) * ((n % m : ℕ) : ℝ) := by
    calc
      ((m : ℝ) ^ 2 * γ / (N : ℝ)) * (((n / m : ℕ) : ℝ) + b) * ((n % m : ℕ) : ℝ) / (m : ℝ) =
          (((m : ℝ) * γ / (N : ℝ)) * (((n / m : ℕ) : ℝ) + b) * ((n % m : ℕ) : ℝ)) *
            (m : ℝ) / (m : ℝ) := by ring
      _ = ((m : ℝ) * γ / (N : ℝ)) * (((n / m : ℕ) : ℝ) + b) * ((n % m : ℕ) : ℝ) :=
        mul_div_cancel_right₀ _ hm_ne
  rw [hcancel]
  ring

/-! ### Continuous Fourier Transform as Weighted Sum of Canonical `Real.sincPi` Functions -/

/-- Normalized sinc function $\mathrm{sinc}(x) = \frac{\sin(\pi x)}{\pi x}$ with
$\mathrm{sinc}(0) = 1$. -/
def _root_.Real.sincPi (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

@[simp]
theorem _root_.Real.sincPi_zero : Real.sincPi 0 = 1 := by
  simp [Real.sincPi]

theorem _root_.Real.sincPi_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Real.sincPi x = Real.sin (Real.pi * x) / (Real.pi * x) := by
  simp [Real.sincPi, hx]

private theorem cexp_neg_two_mul_I_sub_one (θ : ℂ) :
    Complex.exp (-Complex.I * (2 * θ)) - 1 =
      Complex.exp (-Complex.I * θ) * (-2 * Complex.I * Complex.sin θ) := by
  have h1 : -Complex.I * (2 * θ) = (-Complex.I * θ) + (-(θ * Complex.I)) := by ring
  have h2 : (1 : ℂ) = Complex.exp ((-Complex.I * θ) + (θ * Complex.I)) := by
    have h0 : (-Complex.I * θ) + (θ * Complex.I) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  have hneg : -(θ * Complex.I) = (-θ) * Complex.I := by ring
  rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- Unit-interval Fourier integral identity using canonical `Real.sincPi`:
$\int_0^1 e^{-j 2\pi \Delta u}\,du = e^{-j \pi \Delta}\,\mathrm{sinc}(\Delta)$. -/
theorem integral_exp_unit_eq_sincPi (Δ : ℝ) :
    (∫ u in (0 : ℝ)..1, Complex.exp (-Complex.I * (2 * Real.pi * Δ * u : ℝ))) =
      Complex.exp (-Complex.I * (Real.pi * Δ : ℝ)) * (Real.sincPi Δ : ℂ) := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    simp
  · let c : ℂ := -Complex.I * (2 * Real.pi * Δ : ℝ)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hc : c ≠ 0 := by simp [c, hpi, hΔ, Complex.I_ne_zero]
    have hfun :
        (fun u : ℝ => Complex.exp (-Complex.I * (2 * Real.pi * Δ * u : ℝ))) =
          fun u : ℝ => Complex.exp (c * (u : ℂ)) := by
      ext u; congr 1; dsimp [c]; push_cast; ring
    rw [hfun]
    have hderiv :
        ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
            (Complex.exp (c * (u : ℂ))) u := by
      intro u _
      have hd1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      have hd2 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) u := hd1.const_mul c
      have hd3 :
          HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
            (Complex.exp (c * (u : ℂ)) * (c * 1)) u := hd2.cexp
      simpa [mul_div_cancel_right₀ _ hc] using hd3.div_const c
    have hint :
        IntervalIntegrable (fun u : ℝ => Complex.exp (c * (u : ℂ))) volume 0 1 := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [← sub_div, Real.sincPi_of_ne_zero hΔ]
    push_cast
    let θ : ℂ := (Real.pi : ℂ) * (Δ : ℂ)
    have hc_eq : c = -Complex.I * (2 * θ) := by dsimp [c, θ]; push_cast; ring
    have hθ_ne : θ ≠ 0 := by
      dsimp [θ]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpi) (Complex.ofReal_ne_zero.mpr hΔ)
    rw [hc_eq, cexp_neg_two_mul_I_sub_one θ]
    change Complex.exp (-Complex.I * θ) * (-2 * Complex.I * Complex.sin θ) /
        (-Complex.I * (2 * θ)) =
      Complex.exp (-Complex.I * θ) * (Complex.sin θ / θ)
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hθ_ne, hI]

private theorem stepChirpSignal_mul_exp_add_substep (a b ν : ℝ) (i : ℕ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    stepChirpSignal a b ((i : ℝ) + u) *
        Complex.exp (-Complex.I * (2 * Real.pi * ν * ((i : ℝ) + u) : ℝ)) =
      Complex.exp (Complex.I *
          (Real.pi * (a * (i : ℝ) * ((i : ℝ) - 1 + 2 * b) - 2 * ν * (i : ℝ)) : ℝ)) *
        Complex.exp (-Complex.I * (2 * Real.pi * (ν - a * ((i : ℝ) + b)) * u : ℝ)) := by
  rw [stepChirpSignal_def, stepChirpPhase_def,
    integral_stepFreq_nat_add_substep a b i hu, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem intervalIntegrable_stepChirpFourier_unit (a b ν : ℝ) (i : ℕ) :
    IntervalIntegrable
      (fun t : ℝ =>
        stepChirpSignal a b t * Complex.exp (-Complex.I * (2 * Real.pi * ν * t : ℝ)))
      volume (i : ℝ) ((i : ℝ) + 1) := by
  have hcont :
      IntervalIntegrable
        (fun t : ℝ =>
          Complex.exp (Complex.I *
              (Real.pi * (a * (i : ℝ) * ((i : ℝ) - 1 + 2 * b) - 2 * ν * (i : ℝ)) : ℝ)) *
            Complex.exp (-Complex.I *
              (2 * Real.pi * (ν - a * ((i : ℝ) + b)) * (t - (i : ℝ)) : ℝ)))
        volume (i : ℝ) ((i : ℝ) + 1) := by
    apply Continuous.intervalIntegrable; fun_prop
  apply hcont.congr
  intro t ht
  have hle : (i : ℝ) ≤ (i : ℝ) + 1 := by linarith
  rw [Set.uIoc_of_le hle] at ht
  have hu : t - (i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht_eq : t = (i : ℝ) + (t - (i : ℝ)) := by ring
  have h := stepChirpSignal_mul_exp_add_substep a b ν i hu
  rw [← ht_eq] at h
  exact h.symm

private theorem intervalIntegrable_stepChirpFourier_nat (a b ν : ℝ) (T : ℕ) :
    IntervalIntegrable
      (fun t : ℝ =>
        stepChirpSignal a b t * Complex.exp (-Complex.I * (2 * Real.pi * ν * t : ℝ)))
      volume 0 (T : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.cast_add, Nat.cast_one]
    exact ih.trans (intervalIntegrable_stepChirpFourier_unit a b ν T)

private theorem integral_stepChirpFourier_unit (a b ν : ℝ) (i : ℕ) :
    (∫ t in (i : ℝ)..((i : ℝ) + 1),
        stepChirpSignal a b t * Complex.exp (-Complex.I * (2 * Real.pi * ν * t : ℝ))) =
      Complex.exp (Complex.I * (Real.pi * (a * (i : ℝ) ^ 2 +
        2 * (a * b - ν) * (i : ℝ) + a * b - ν) : ℝ)) *
        (Real.sincPi (ν - a * ((i : ℝ) + b)) : ℂ) := by
  have hcomp :=
    integral_comp_add_left
      (fun t : ℝ =>
        stepChirpSignal a b t * Complex.exp (-Complex.I * (2 * Real.pi * ν * t : ℝ)))
      (i : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [add_zero] at hcomp
  rw [← hcomp]
  have hcongr :
      (∫ u in (0 : ℝ)..1,
          stepChirpSignal a b ((i : ℝ) + u) *
            Complex.exp (-Complex.I * (2 * Real.pi * ν * ((i : ℝ) + u) : ℝ))) =
        ∫ u in (0 : ℝ)..1,
          Complex.exp (Complex.I *
              (Real.pi * (a * (i : ℝ) * ((i : ℝ) - 1 + 2 * b) - 2 * ν * (i : ℝ)) : ℝ)) *
            Complex.exp (-Complex.I * (2 * Real.pi * (ν - a * ((i : ℝ) + b)) * u : ℝ)) := by
    apply integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    exact stepChirpSignal_mul_exp_add_substep a b ν i hu
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_exp_unit_eq_sincPi (ν - a * ((i : ℝ) + b)),
    ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Finite-duration continuous Fourier transform of the step-chirp signal on $[0, T]$ (Eq. (16)):
$C(\nu) = \sum_{i=0}^{T-1} e^{j\pi [a i^2 + 2(a b - \nu)i + a b - \nu]}
\mathrm{sinc}(\nu - a(i + b))$. -/
theorem stepChirpFourier_eq_sum_sinc (a b : ℝ) (T : ℕ) (ν : ℝ) :
    stepChirpFourier a b T ν =
      ∑ i ∈ Finset.range T,
        Complex.exp (Complex.I * (Real.pi * (a * (i : ℝ) ^ 2 +
          2 * (a * b - ν) * (i : ℝ) + a * b - ν) : ℝ)) *
          (Real.sincPi (ν - a * ((i : ℝ) + b)) : ℂ) := by
  rw [stepChirpFourier_def]
  induction T with
  | zero => simp
  | succ T ih =>
    have hint1 := intervalIntegrable_stepChirpFourier_nat a b ν T
    have hint2 := intervalIntegrable_stepChirpFourier_unit a b ν T
    rw [Nat.cast_add, Nat.cast_one, ← integral_add_adjacent_intervals hint1 hint2, ih,
      Finset.sum_range_succ, integral_stepChirpFourier_unit a b ν T]

/-! ### Analog-to-Digital Passband Scaling and Theorem 1 -/

theorem sincPi_at_analogPassbandLow (a b : ℝ) :
    Real.sincPi (analogPassbandLow a b - a * ((0 : ℝ) + b)) = Real.sincPi (-a / 2) := by
  congr 1; rw [analogPassbandLow_def]; ring

theorem sincPi_at_analogPassbandHigh (a b : ℝ) {T : ℕ} (hT : 0 < T) :
    Real.sincPi (analogPassbandHigh a b T - a * (((T - 1 : ℕ) : ℝ) + b)) =
      Real.sincPi (a / 2) := by
  congr 1; rw [analogPassbandHigh_def, Nat.cast_sub hT, Nat.cast_one]; ring

theorem analogPassband_width (a b : ℝ) (T : ℕ) :
    analogPassbandHigh a b T - analogPassbandLow a b = a * (T : ℝ) := by
  rw [analogPassbandHigh_def, analogPassbandLow_def]; ring

/-- Lower digital passband edge identity (Eq. (17)):
$\frac{2\pi \gamma}{a T} f_0 = \frac{2\pi}{N} m \gamma (b - \frac{1}{2}) = \omega_0$. -/
theorem digitalPassbandLow_eq {a b γ : ℝ} {m N T : ℕ}
    (ha : a ≠ 0) (hγ : γ ≠ 0) (hT : T ≠ 0)
    (hm : (m : ℝ) = a * (T : ℝ) / γ) (hNmT : N = m * T) :
    (2 * Real.pi * γ / (a * (T : ℝ))) * analogPassbandLow a b = gscOmega0 N m γ b := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  have hm_ne : (m : ℝ) ≠ 0 := by rw [hm]; exact div_ne_zero (mul_ne_zero ha hT_ne) hγ
  have hN_cast : (N : ℝ) = (m : ℝ) * (T : ℝ) := by exact_mod_cast hNmT
  rw [analogPassbandLow_def, gscOmega0_def, hN_cast]
  field_simp [ha, hT_ne, hm_ne]

/-- Upper digital passband edge identity:
$\frac{2\pi \gamma}{a T} f_1 = \omega_0 + 2\pi \gamma$. -/
theorem digitalPassbandHigh_eq {a b γ : ℝ} {m N T : ℕ}
    (ha : a ≠ 0) (hγ : γ ≠ 0) (hT : T ≠ 0)
    (hm : (m : ℝ) = a * (T : ℝ) / γ) (hNmT : N = m * T) :
    (2 * Real.pi * γ / (a * (T : ℝ))) * analogPassbandHigh a b T =
      gscOmega0 N m γ b + 2 * Real.pi * γ := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  have hlow := digitalPassbandLow_eq (b := b) ha hγ hT hm hNmT
  have hdiff : analogPassbandHigh a b T = analogPassbandLow a b + a * (T : ℝ) := by
    rw [analogPassbandHigh_def, analogPassbandLow_def]; ring
  rw [hdiff, mul_add, hlow]
  congr 1
  field_simp [ha, hT_ne]

/-- Rescaling the analog passband $[f_0, f_1]$ by the oversampling factor $2\pi\gamma/(aT) > 0$
produces the exact digital passband $[\omega_0, \omega_0 + 2\pi\gamma]$. -/
theorem digitalPassband_image_eq {a b γ : ℝ} {m N T : ℕ}
    (ha : 0 < a) (hγ : 0 < γ) (hT : 0 < T)
    (hm : (m : ℝ) = a * (T : ℝ) / γ) (hNmT : N = m * T) :
    ((fun f : ℝ ↦ (2 * Real.pi * γ / (a * (T : ℝ))) * f) ''
      Set.Icc (analogPassbandLow a b) (analogPassbandHigh a b T)) =
        gscPassband N m γ b := by
  have hscale_pos : 0 < 2 * Real.pi * γ / (a * (T : ℝ)) := by positivity
  have hle : analogPassbandLow a b ≤ analogPassbandHigh a b T := by
    have hw := analogPassband_width a b T
    have hpos : 0 ≤ a * (T : ℝ) := by positivity
    linarith
  rw [Set.image_mul_left_Icc hscale_pos.le hle,
    digitalPassbandLow_eq ha.ne' hγ.ne' hT.ne' hm hNmT,
    digitalPassbandHigh_eq ha.ne' hγ.ne' hT.ne' hm hNmT, gscPassband_def]

/-- The sampled continuous step-chirp phase at rate $m$ with slope $a = m^2 \gamma / N$ equals
$\frac{2\pi}{N} m \zeta_n$. -/
theorem samplePhase_eq_two_pi_div_mul_gscZeta (b γ : ℝ) (N : ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    samplePhase ((m : ℝ) ^ 2 * γ / (N : ℝ)) b m n =
      2 * Real.pi * ((m : ℝ) * gscZeta γ b m n) / (N : ℝ) := by
  rw [samplePhase_eq_gsc b γ N hm n, gscZeta_def]
  ring

/-- Each entry of the GSC sequence equals $\frac{1}{\sqrt{N}} c(n / m)$, where $c(t)$ is the
continuous step-chirp signal with chirp slope $a = m^2 \gamma / N$. -/
theorem gscSeq_eq_sampled_stepChirpSignal {N m : ℕ} (hm : 0 < m) (γ b : ℝ) (n : Fin N) :
    gscSeq N m γ b n =
      (1 / Real.sqrt (N : ℝ) : ℝ) *
        stepChirpSignal ((m : ℝ) ^ 2 * γ / (N : ℝ)) b ((n.1 : ℝ) / (m : ℝ)) := by
  rw [gscSeq_def, stepChirpSignal_sample,
    samplePhase_eq_two_pi_div_mul_gscZeta b γ N hm n.1, omegaNExp_def]
  congr 2; push_cast; ring

theorem isConstantModulus_gscSeq (N m : ℕ) (γ b : ℝ) :
    IsConstantModulus (gscSeq N m γ b) := by
  rw [isConstantModulus_def]
  intro n
  rw [gscSeq_def, norm_mul, norm_omegaNExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]

@[simp, grind =]
theorem sequenceEnergy_gscSeq {N : ℕ} (hN : 0 < N) (m : ℕ) (γ b : ℝ) :
    sequenceEnergy (gscSeq N m γ b) = 1 :=
  (isConstantModulus_gscSeq N m γ b).sequenceEnergy_eq_one hN

theorem gscPassband_width (N m : ℕ) (γ b : ℝ) :
    (gscOmega0 N m γ b + 2 * Real.pi * γ) - gscOmega0 N m γ b = 2 * Real.pi * γ := by
  ring

theorem gscBeamDir_mem_Ico (N m : ℕ) (γ b : ℝ) :
    gscBeamDir N m γ b ∈ Set.Ico (-1 : ℝ) 1 := by
  rw [gscBeamDir_def]
  exact modIco_mem_Ico (by norm_num) _

theorem isModIco_gscBeamDir (N m : ℕ) (γ b : ℝ) :
    IsModIco (-1) 1 ((2 / (N : ℝ)) * (m : ℝ) * γ * (b - 1 / 2) + γ) (gscBeamDir N m γ b) := by
  rw [gscBeamDir_def]
  exact isModIco_modIco (by norm_num) _

/-- Before reduction modulo $[-1, 1)$, the unreduced beam center equals $\omega_0 / \pi + \gamma$,
the midpoint of the directional-cosine passband $[\omega_0 / \pi, \omega_0 / \pi + 2\gamma)$. -/
theorem unreducedBeamDir_eq_omega0_div_pi_add_gamma (N m : ℕ) (γ b : ℝ) :
    (2 / (N : ℝ)) * (m : ℝ) * γ * (b - 1 / 2) + γ =
      gscOmega0 N m γ b / Real.pi + γ := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [gscOmega0_def]
  field_simp [hpi]

theorem gscBeamCoverage_width (N m : ℕ) (γ b : ℝ) :
    (gscBeamDir N m γ b + γ) - (gscBeamDir N m γ b - γ) = 2 * γ := by
  ring

/-- For $N > 0$, $m \mid N$, and $1 / N \le \gamma$, the continuous step-chirp duration
$T = N / m$ and slope $a = m^2 \gamma / N$ satisfy the Nyquist condition $a T^2 = N \gamma \ge 1$.
-/
theorem chirpSlope_mul_duration_sq_ge_one {N m : ℕ} (hN : 0 < N) (hm : m ∣ N)
    {γ : ℝ} (hγ_lower : 1 / (N : ℝ) ≤ γ) :
    1 ≤ ((m : ℝ) ^ 2 * γ / (N : ℝ)) * ((N / m : ℕ) : ℝ) ^ 2 := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hNm : ((N / m : ℕ) : ℝ) * (m : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hm
  have hT : ((N / m : ℕ) : ℝ) = (N : ℝ) / (m : ℝ) := by
    rw [eq_div_iff hm_ne, hNm]
  have hprod : ((m : ℝ) ^ 2 * γ / (N : ℝ)) * ((N / m : ℕ) : ℝ) ^ 2 = (N : ℝ) * γ := by
    rw [hT]; field_simp [hN_pos.ne', hm_ne]
  rw [hprod]
  have h1 : 1 ≤ γ * (N : ℝ) := (div_le_iff₀ hN_pos).mp hγ_lower
  linarith

/-- Theorem 1: for every valid parameter tuple
$(N, m, \gamma, b)$ with $N \in \mathbb{Z}^+$, $m \mid N$, $\frac{1}{N} \le \gamma \le 1$, and
$b \in \mathbb{R}$, setting $T = N / m$ and $a = m^2 \gamma / N$ yields a valid continuous
step-chirp signal ($a > 0$, $a T^2 \ge 1$, $m = a T / \gamma \ge a T$, $N = m T$) whose
normalized rate-$m$ samples coincide with `gscSeq N m γ b` (a unit-energy constant-modulus
sequence), whose rescaled analog passband $[f_0, f_1]$ equals `gscPassband N m γ b` (of digital
bandwidth $2\pi\gamma \le 2\pi$), and whose beam-pointing direction
$u_0 = \mathrm{gscBeamDir}\ N\ m\ \gamma\ b \in [-1, 1)$ satisfies Eq. (20). -/
theorem gsc_theorem {N m : ℕ} (hN : 0 < N) (hm : m ∣ N) {γ : ℝ}
    (hγ_lower : 1 / (N : ℝ) ≤ γ) (hγ_upper : γ ≤ 1) (b : ℝ) :
    let T : ℕ := N / m
    let a : ℝ := (m : ℝ) ^ 2 * γ / (N : ℝ)
    0 < a ∧ 1 ≤ a * (T : ℝ) ^ 2 ∧ (m : ℝ) = a * (T : ℝ) / γ ∧ a * (T : ℝ) ≤ (m : ℝ) ∧
      N = m * T ∧ IsConstantModulus (gscSeq N m γ b) ∧
      sequenceEnergy (gscSeq N m γ b) = 1 ∧
      (∀ n : Fin N, gscSeq N m γ b n =
        (1 / Real.sqrt (N : ℝ) : ℝ) * stepChirpSignal a b ((n.1 : ℝ) / (m : ℝ))) ∧
      ((fun f : ℝ ↦ (2 * Real.pi * γ / (a * (T : ℝ))) * f) ''
        Set.Icc (analogPassbandLow a b) (analogPassbandHigh a b T)) = gscPassband N m γ b ∧
      2 * Real.pi * γ ≤ 2 * Real.pi ∧
      IsModIco (-1) 1 (gscOmega0 N m γ b / Real.pi + γ) (gscBeamDir N m γ b) := by
  intro T a
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hγ_pos : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr hN_pos) hγ_lower
  have hNmT : N = m * T := by dsimp [T]; rw [Nat.mul_div_cancel' hm]
  have hT_pos : 0 < T := by
    by_contra h0
    have hT0 : T = 0 := Nat.eq_zero_of_not_pos h0
    rw [hT0, mul_zero] at hNmT
    exact hN.ne' hNmT
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hm_eq : (m : ℝ) = a * (T : ℝ) / γ := by
    have hN_cast : (N : ℝ) = (m : ℝ) * (T : ℝ) := by exact_mod_cast hNmT
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    dsimp [a]
    rw [hN_cast]
    field_simp [hm_ne, hγ_pos.ne']
  have h_oversample : a * (T : ℝ) ≤ (m : ℝ) := by
    have h1 : a * (T : ℝ) = (m : ℝ) * γ := by
      rw [hm_eq, div_mul_cancel₀ _ hγ_pos.ne']
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have h_bw : 2 * Real.pi * γ ≤ 2 * Real.pi := by
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith
  refine ⟨ha_pos, chirpSlope_mul_duration_sq_ge_one hN hm hγ_lower, hm_eq, h_oversample, hNmT,
    isConstantModulus_gscSeq N m γ b, sequenceEnergy_gscSeq hN m γ b,
    fun n ↦ gscSeq_eq_sampled_stepChirpSignal hm_pos γ b n,
    digitalPassband_image_eq ha_pos hγ_pos hT_pos hm_eq hNmT, h_bw, ?_⟩
  rw [← unreducedBeamDir_eq_omega0_div_pi_add_gamma]
  exact isModIco_gscBeamDir N m γ b

end Papers.arxiv_2404_16327
