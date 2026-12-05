module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyue Zheng, Mingyao Cui, Zidong Wu,
   Linglong Dai, "Near-Field Wideband Beam Training Based on Distance-Dependent Beam Split",
   arXiv:2406.07989 (v1), https://arxiv.org/abs/2406.07989. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import PaperLib.Analysis.Fourier.Summability.Kernels

import Mathlib.Tactic.Positivity

/-!
# Near-Field Wideband Channel Model and TD-PS Array Gain Foundations

This module formalizes Section II (`rainbow.tex`) and the fundamental periodicity and focusing
analysis of Section III-A (`rainbow.tex`) for near-field wideband XL-MIMO beam training with
time-delay and phase-shift (TD-PS) hybrid precoding.

## Main declarations

* `Papers.arxiv_2406_07989.subcarrierFreq`, `Papers.arxiv_2406_07989.antennaSpacing`,
  `Papers.arxiv_2406_07989.wavenumber`:
  OFDM subcarrier frequencies `f_m`, half-wavelength antenna spacing `d = c / (2 f_c)`, and
  wavenumber `k = 2 π f / c`.
* `Papers.arxiv_2406_07989.sphericalArrayResponse`,
  `Papers.arxiv_2406_07989.fresnelArrayResponse`, `Papers.arxiv_2406_07989.losChannel`:
  spherical-wave and Fresnel-approximated near-field ULA response vectors in
  `EuclideanSpace ℂ (Fin (2 * N + 1))` together with their unit-norm lemmas.
* `Papers.arxiv_2406_07989.tdBeamformer`, `Papers.arxiv_2406_07989.psPhaseShift`,
  `Papers.arxiv_2406_07989.psBeamformer`, `Papers.arxiv_2406_07989.arrayGain`:
  TD/PS beamforming vectors, Hadamard product reduction (`Matrix.hadamard`) to the 2D array
  gain `G(x, y)`, bounds `0 ≤ G(x, y) ≤ 1`, and 2D periodicity (`2π/d, 2π/d²`) as well as the
  half-period symmetry `(π/d, π/d²)`.
* `Papers.arxiv_2406_07989.dirichletKernelSinc`,
  `Papers.arxiv_2406_07989.arrayGain_zero_right_eq_abs_dirichletKernelSinc`:
  far-field array gain reduction to `AddCircle.circleDirichletKernel` and its closed-form
  Dirichlet sinc quotient.
* `Papers.arxiv_2406_07989.tdpsFocusAngle`, `Papers.arxiv_2406_07989.tdpsFocusRing`,
  `Papers.arxiv_2406_07989.arrayGain_eq_one_iff`,
  `Papers.arxiv_2406_07989.arrayGain_at_tdpsFocus_eq_one`:
  exact characterization of global maximizers `G(x, y) = 1` and the frequency-dependent
  angle/distance-ring focusing equations.

## Source correspondence

* `rainbow.tex` (`arXiv:2406.07989v1`):
  - Section II-A: `subcarrierFreq`, `pathGain`, `sphericalArrayResponse`,
    `fresnelArrayResponse`, `losChannel`.
  - Section II-C (`\label{Sec_2_Subsec_2}`, `\eqref{tdd1}`–`\eqref{eq_l2}`): `tdDelay`,
    `tdBeamformer`, `psPhaseShift`, `psBeamformer`, `arrayGain`,
    `norm_tdpsTranspose_fresnelArrayResponse`.
  - Section III-A (`\label{sec:Far-field-beam-split}`–`\eqref{eq_alpha}`):
    `dirichletKernelSinc`, `arrayGain_zero_right_eq_abs_dirichletKernelSinc`,
    `arrayGain_farField_periodic`, `arrayGain_periodic`, `tdpsFocusAngle`, `tdpsFocusRing`,
    `arrayGain_at_tdpsFocus_eq_one`.

## Formalization Notes

* In `rainbow.tex:283`, `[w^{PS}]_n` includes a normalizing factor `1 / √N_t`, whereas the
  hardware phase-shifter array multiplies entrywise by unit-modulus phases `exp (-j k_c (...))`
  so that `|(w^{TD} ⊙ w^{PS})^T b_m|` equals `G(...)` with factor `1 / N_t` in `\eqref{eq_gain}`
  (`rainbow.tex:289`) rather than `N_t^{-3/2}`. Both `psPhaseShift` (unit modulus) and
  `psBeamformer` (unit norm) are defined below.
* In `rainbow.tex:334`, the far-field gain `G(..., 0)` omits the absolute value around `Ξ_{N_t}`,
  whereas `\eqref{gain_theta}` (`rainbow.tex:1068`) includes `|·|`.
* In `rainbow.tex:396`, `G` is invariant not only under `(2π p / d, 2π q / d²)` but also under
  `(π / d, π / d²)`, so the full maximizer lattice is `{(a π / d, b π / d²) : a ≡ b (mod 2)}`.
-/

public section

noncomputable section

open Complex Real Finset

namespace Papers.arxiv_2406_07989

/-! ### ULA Indexing and Physical Parameters -/

/-- Odd ULA antenna count `N_t = 2 * N + 1` (`rainbow.tex:173`). -/
def antennaCount (N : ℕ) : ℕ := 2 * N + 1

/-- Definitional equality for `antennaCount`. -/
theorem antennaCount_def (N : ℕ) : antennaCount N = 2 * N + 1 := by rfl

/-- Positivity of `antennaCount N` in `ℕ`. -/
@[simp] theorem antennaCount_pos (N : ℕ) : 0 < antennaCount N := by
  simp [antennaCount]

/-- Positivity of `(antennaCount N : ℝ)`. -/
theorem antennaCount_cast_pos (N : ℕ) : (0 : ℝ) < (antennaCount N : ℝ) := by
  exact_mod_cast antennaCount_pos N

/-- Signed antenna offset `n ∈ {-N, ..., N}` for index `i : Fin (2 * N + 1)`. -/
def ulaIndex (N : ℕ) (i : Fin (2 * N + 1)) : ℤ := (i : ℤ) - (N : ℤ)

/-- Definitional equality for `ulaIndex`. -/
theorem ulaIndex_def (N : ℕ) (i : Fin (2 * N + 1)) : ulaIndex N i = (i : ℤ) - (N : ℤ) := by rfl

/-- Bounds `-N ≤ ulaIndex N i ≤ N`. -/
theorem ulaIndex_mem_Icc (N : ℕ) (i : Fin (2 * N + 1)) :
    ulaIndex N i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  simp only [ulaIndex_def, Finset.mem_Icc]
  omega

/-- Bijection between `Fin (2 * N + 1)` and `Finset.Icc (-(N : ℤ)) N` given by `ulaIndex N`. -/
theorem sum_fin_eq_sum_Icc {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℤ → M) :
    ∑ i : Fin (2 * N + 1), f (ulaIndex N i) = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n := by
  refine Finset.sum_bij (fun i _ ↦ ulaIndex N i) (fun i _ ↦ ulaIndex_mem_Icc N i) ?_ ?_ ?_
  · intro a _ b _ hab
    simp only [ulaIndex_def] at hab
    exact Fin.ext (by omega)
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    refine ⟨⟨(n + N).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only [ulaIndex_def]
    omega
  · intro _ _; rfl

/-- Lower band edge `f_L = f_c - B / 2` (`rainbow.tex:172`). -/
def lowerFreq (fc B : ℝ) : ℝ := fc - B / 2

/-- Upper band edge `f_H = f_c + B / 2` (`rainbow.tex:172`). -/
def upperFreq (fc B : ℝ) : ℝ := fc + B / 2

/-- Definitional equality for `lowerFreq`. -/
theorem lowerFreq_def (fc B : ℝ) : lowerFreq fc B = fc - B / 2 := by rfl

/-- Definitional equality for `upperFreq`. -/
theorem upperFreq_def (fc B : ℝ) : upperFreq fc B = fc + B / 2 := by rfl

/-- Frequency of the `m`-th OFDM subcarrier (0-indexed `m = 0, ..., M - 1`, corresponding to
1-indexed `1, ..., M` in `rainbow.tex:172`): `f_m = f_c + (B / M) * (m - (M - 1) / 2)`. -/
def subcarrierFreq (fc B : ℝ) (M m : ℕ) : ℝ :=
  fc + (B / (M : ℝ)) * ((m : ℝ) - ((M : ℝ) - 1) / 2)

/-- Definitional equality for `subcarrierFreq`. -/
theorem subcarrierFreq_def (fc B : ℝ) (M m : ℕ) :
    subcarrierFreq fc B M m = fc + (B / (M : ℝ)) * ((m : ℝ) - ((M : ℝ) - 1) / 2) := by rfl

/-- Subcarrier frequency spacing `f_{m+1} - f_m = B / M`. -/
theorem subcarrierFreq_succ_sub (fc B : ℝ) (M m : ℕ) :
    subcarrierFreq fc B M (m + 1) - subcarrierFreq fc B M m = B / (M : ℝ) := by
  simp only [subcarrierFreq_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Lower-band bound `f_L < f_0` for `0 < B` and `0 < M`. -/
theorem lowerFreq_lt_subcarrierFreq_zero {fc B : ℝ} {M : ℕ} (hB : 0 < B) (hM : 0 < M) :
    lowerFreq fc B < subcarrierFreq fc B M 0 := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [lowerFreq_def, subcarrierFreq_def]
  simp only [Nat.cast_zero, zero_sub]
  have h1 : fc + (B / (M : ℝ)) * (-(((M : ℝ) - 1) / 2)) = fc - B / 2 + B / (2 * (M : ℝ)) := by
    field_simp; ring
  rw [h1]
  linarith [div_pos hB (mul_pos two_pos hMr)]

/-- Monotonicity of `subcarrierFreq` in `m` for `0 ≤ B`. -/
theorem subcarrierFreq_mono {fc B : ℝ} (hB : 0 ≤ B) {M m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    subcarrierFreq fc B M m₁ ≤ subcarrierFreq fc B M m₂ := by
  rw [subcarrierFreq_def, subcarrierFreq_def]
  have hm' : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
  have hBM : 0 ≤ B / (M : ℝ) := div_nonneg hB (Nat.cast_nonneg M)
  nlinarith

/-- Strict monotonicity of `subcarrierFreq` in `m` for `0 < B` and `0 < M`. -/
theorem subcarrierFreq_strictMono {fc B : ℝ} (hB : 0 < B) {M : ℕ} (hM : 0 < M) :
    StrictMono (subcarrierFreq fc B M) := by
  intro m₁ m₂ hm
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBM : 0 < B / (M : ℝ) := div_pos hB hMr
  have hm' : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hm
  rw [subcarrierFreq_def, subcarrierFreq_def]
  nlinarith

/-- Upper-band bound `f_{M-1} < f_H` for `0 < B` and `0 < M`. -/
theorem subcarrierFreq_last_lt_upperFreq {fc B : ℝ} {M : ℕ} (hB : 0 < B) (hM : 0 < M) :
    subcarrierFreq fc B M (M - 1) < upperFreq fc B := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [subcarrierFreq_def, upperFreq_def]
  have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub hM, Nat.cast_one]
  rw [hcast]
  have h1 : fc + (B / (M : ℝ)) * (((M : ℝ) - 1) - ((M : ℝ) - 1) / 2) =
      fc + B / 2 - B / (2 * (M : ℝ)) := by
    field_simp; ring
  rw [h1]
  linarith [div_pos hB (mul_pos two_pos hMr)]

/-- Every subcarrier frequency lies strictly inside `(f_L, f_H)` when `0 < B`, `0 < M`, `m < M`. -/
theorem subcarrierFreq_mem_Ioo {fc B : ℝ} {M m : ℕ} (hB : 0 < B) (hm : m < M) :
    subcarrierFreq fc B M m ∈ Set.Ioo (lowerFreq fc B) (upperFreq fc B) := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le m) hm
  refine ⟨lt_of_lt_of_le (lowerFreq_lt_subcarrierFreq_zero hB hM)
      (subcarrierFreq_mono hB.le (Nat.zero_le m)),
    lt_of_le_of_lt (subcarrierFreq_mono hB.le (Nat.le_sub_one_of_lt hm))
      (subcarrierFreq_last_lt_upperFreq hB hM)⟩

/-- Positivity of `subcarrierFreq` when `0 < lowerFreq fc B`, `0 < B`, and `m < M`. -/
theorem subcarrierFreq_pos {fc B : ℝ} {M m : ℕ} (hfL : 0 < lowerFreq fc B) (hB : 0 < B)
    (hm : m < M) : 0 < subcarrierFreq fc B M m :=
  lt_trans hfL (subcarrierFreq_mem_Ioo hB hm).1

/-- Wavelength `λ = c / f` (`rainbow.tex:172`). -/
def wavelength (c f : ℝ) : ℝ := c / f

/-- Half-wavelength ULA antenna spacing `d = λ_c / 2 = c / (2 * f_c)` (`rainbow.tex:172`). -/
def antennaSpacing (c fc : ℝ) : ℝ := c / (2 * fc)

/-- Wavenumber `k = 2 * π * f / c` (`rainbow.tex:189`). -/
def wavenumber (c f : ℝ) : ℝ := 2 * Real.pi * f / c

/-- Definitional equality for `wavelength`. -/
theorem wavelength_def (c f : ℝ) : wavelength c f = c / f := by rfl

/-- Definitional equality for `antennaSpacing`. -/
theorem antennaSpacing_def (c fc : ℝ) : antennaSpacing c fc = c / (2 * fc) := by rfl

/-- Definitional equality for `wavenumber`. -/
theorem wavenumber_def (c f : ℝ) : wavenumber c f = 2 * Real.pi * f / c := by rfl

/-- Positivity of `antennaSpacing` for `0 < c` and `0 < fc`. -/
theorem antennaSpacing_pos {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc) :
    0 < antennaSpacing c fc :=
  div_pos hc (mul_pos two_pos hfc)

/-- Positivity of `wavenumber` for `0 < c` and `0 < f`. -/
theorem wavenumber_pos {c f : ℝ} (hc : 0 < c) (hf : 0 < f) : 0 < wavenumber c f :=
  div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hf) hc

/-- Key identity `d * k_c = π` for `d = c / (2 f_c)` and `k_c = 2 π f_c / c`. -/
theorem antennaSpacing_mul_wavenumber_center {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) :
    antennaSpacing c fc * wavenumber c fc = Real.pi := by
  rw [antennaSpacing_def, wavenumber_def]
  field_simp

/-- Key identity `d * k_f = π * (f / f_c)` for `d = c / (2 f_c)` and `k_f = 2 π f / c`. -/
theorem antennaSpacing_mul_wavenumber {c fc f : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) :
    antennaSpacing c fc * wavenumber c f = Real.pi * (f / fc) := by
  rw [antennaSpacing_def, wavenumber_def]
  field_simp

/-- Ratio of wavenumbers `k_c / k_f = f_c / f`. -/
theorem wavenumber_center_div_wavenumber {c fc f : ℝ} (hc : c ≠ 0) (hf : f ≠ 0) :
    wavenumber c fc / wavenumber c f = fc / f := by
  rw [wavenumber_def, wavenumber_def]
  field_simp

/-- LoS path gain `β_f = λ_f / (4 π r) = c / (4 π f r)` (`rainbow.tex:191`). -/
def pathGain (c f r : ℝ) : ℝ := c / (4 * Real.pi * f * r)

/-- Definitional equality for `pathGain`. -/
theorem pathGain_def (c f r : ℝ) : pathGain c f r = c / (4 * Real.pi * f * r) := by rfl

/-- Relationship `β_f = (f_c / f) * β_c` (`rainbow.tex:195`). -/
theorem pathGain_eq_freq_ratio_mul {c fc f r : ℝ} (hfc : fc ≠ 0) (hf : f ≠ 0) :
    pathGain c f r = (fc / f) * pathGain c fc r := by
  rw [pathGain_def, pathGain_def]
  field_simp

/-- Distance-ring parameter `α = (1 - θ²) / (2 r)` (`rainbow.tex:205`). -/
def distanceRingParam (θ r : ℝ) : ℝ := (1 - θ ^ 2) / (2 * r)

/-- Definitional equality for `distanceRingParam`. -/
theorem distanceRingParam_def (θ r : ℝ) :
    distanceRingParam θ r = (1 - θ ^ 2) / (2 * r) := by rfl

/-- Distance from the `n`-th antenna element to the user (`rainbow.tex:201`). -/
def antennaDistance (d r θ : ℝ) (n : ℤ) : ℝ :=
  Real.sqrt (r ^ 2 + ((n : ℝ) * d) ^ 2 - 2 * r * θ * ((n : ℝ) * d))

/-- Definitional equality for `antennaDistance`. -/
theorem antennaDistance_def (d r θ : ℝ) (n : ℤ) :
    antennaDistance d r θ n =
      Real.sqrt (r ^ 2 + ((n : ℝ) * d) ^ 2 - 2 * r * θ * ((n : ℝ) * d)) := by rfl

/-! ### Channel and Beamforming Vectors on `EuclideanSpace` -/

private lemma norm_unitPhaseVec (N : ℕ) (v : EuclideanSpace ℂ (Fin (2 * N + 1)))
    (φ : Fin (2 * N + 1) → ℝ)
    (hv : ∀ i, v i = ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (φ i : ℂ))) : ‖v‖ = 1 := by
  have hNt : (0 : ℝ) < (antennaCount N : ℝ) := antennaCount_cast_pos N
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin (2 * N + 1), ‖v i‖ ^ 2 = 1 / (antennaCount N : ℝ) := by
      intro i
      rw [hv i, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_nonneg (by positivity), div_pow, one_pow,
        Real.sq_sqrt hNt.le]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, antennaCount_def]
    field_simp
  nlinarith [norm_nonneg v]

/-- Exact spherical-wave near-field array response vector `a_m(θ, r)` (`rainbow.tex:199`) in
`EuclideanSpace ℂ (Fin (2 * N + 1))`. -/
def sphericalArrayResponse (N : ℕ) (d k r θ : ℝ) : EuclideanSpace ℂ (Fin (2 * N + 1)) :=
  (WithLp.equiv 2 (Fin (2 * N + 1) → ℂ)).symm fun i ↦
    ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((k * (antennaDistance d r θ (ulaIndex N i) - r) : ℝ) : ℂ))

/-- Coordinate formula for `sphericalArrayResponse`. -/
@[simp, grind =] theorem sphericalArrayResponse_apply (N : ℕ) (d k r θ : ℝ)
    (i : Fin (2 * N + 1)) :
    sphericalArrayResponse N d k r θ i =
      ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((k * (antennaDistance d r θ (ulaIndex N i) - r) : ℝ) : ℂ)) :=
  by rfl

/-- `sphericalArrayResponse` has unit `ℓ₂` norm. -/
theorem norm_sphericalArrayResponse (N : ℕ) (d k r θ : ℝ) :
    ‖sphericalArrayResponse N d k r θ‖ = 1 := by
  refine norm_unitPhaseVec N _ (fun i ↦ -(k * (antennaDistance d r θ (ulaIndex N i) - r)))
    fun i ↦ ?_
  rw [sphericalArrayResponse_apply]; congr 2; push_cast; ring

/-- Fresnel-approximated near-field array response vector `b_m(θ, α)` (`rainbow.tex:209`) in
`EuclideanSpace ℂ (Fin (2 * N + 1))`. -/
def fresnelArrayResponse (N : ℕ) (d k θ α : ℝ) : EuclideanSpace ℂ (Fin (2 * N + 1)) :=
  (WithLp.equiv 2 (Fin (2 * N + 1) → ℂ)).symm fun i ↦
    ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((k * ((ulaIndex N i : ℝ) * d * θ -
        ((ulaIndex N i : ℝ) * d) ^ 2 * α) : ℝ) : ℂ))

/-- Coordinate formula for `fresnelArrayResponse`. -/
@[simp, grind =] theorem fresnelArrayResponse_apply (N : ℕ) (d k θ α : ℝ)
    (i : Fin (2 * N + 1)) :
    fresnelArrayResponse N d k θ α i =
      ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((k * ((ulaIndex N i : ℝ) * d * θ -
          ((ulaIndex N i : ℝ) * d) ^ 2 * α) : ℝ) : ℂ)) :=
  by rfl

/-- `fresnelArrayResponse` has unit `ℓ₂` norm. -/
theorem norm_fresnelArrayResponse (N : ℕ) (d k θ α : ℝ) :
    ‖fresnelArrayResponse N d k θ α‖ = 1 :=
  norm_unitPhaseVec N _ _ (fresnelArrayResponse_apply N d k θ α)

/-- LoS near-field wideband channel vector `h_m` (`rainbow.tex:187`). -/
def losChannel (N : ℕ) (c f d r θ : ℝ) : EuclideanSpace ℂ (Fin (2 * N + 1)) :=
  (((Real.sqrt (antennaCount N : ℝ) * pathGain c f r : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((wavenumber c f * r : ℝ) : ℂ))) •
      sphericalArrayResponse N d (wavenumber c f) r θ

/-- Definitional equality for `losChannel`. -/
theorem losChannel_def (N : ℕ) (c f d r θ : ℝ) :
    losChannel N c f d r θ =
      (((Real.sqrt (antennaCount N : ℝ) * pathGain c f r : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((wavenumber c f * r : ℝ) : ℂ))) •
          sphericalArrayResponse N d (wavenumber c f) r θ := by rfl

/-- Time-delay value `τ^{(n)'} = (n d θ_t' - n² d² α_t') / c` (`rainbow.tex:267, 775`). -/
def tdDelay (d θt αt c : ℝ) (n : ℤ) : ℝ :=
  ((n : ℝ) * d * θt - ((n : ℝ) * d) ^ 2 * αt) / c

/-- Definitional equality for `tdDelay`. -/
theorem tdDelay_def (d θt αt c : ℝ) (n : ℤ) :
    tdDelay d θt αt c n = ((n : ℝ) * d * θt - ((n : ℝ) * d) ^ 2 * αt) / c := by rfl

/-- Adjustable time-delay beamforming vector `w_m^{TD}(θ_t', α_t')` (`rainbow.tex:269`). -/
def tdBeamformer (N : ℕ) (d k θt αt : ℝ) : EuclideanSpace ℂ (Fin (2 * N + 1)) :=
  (WithLp.equiv 2 (Fin (2 * N + 1) → ℂ)).symm fun i ↦
    ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((k * ((ulaIndex N i : ℝ) * d * θt -
        ((ulaIndex N i : ℝ) * d) ^ 2 * αt) : ℝ) : ℂ))

/-- Coordinate formula for `tdBeamformer`. -/
@[simp, grind =] theorem tdBeamformer_apply (N : ℕ) (d k θt αt : ℝ) (i : Fin (2 * N + 1)) :
    tdBeamformer N d k θt αt i =
      ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((k * ((ulaIndex N i : ℝ) * d * θt -
          ((ulaIndex N i : ℝ) * d) ^ 2 * αt) : ℝ) : ℂ)) :=
  by rfl

/-- Agreement between delay formulation `exp (-j 2 π f τ^{(n)'})` (`rainbow.tex:265`) and
`tdBeamformer` (`rainbow.tex:269`). -/
theorem tdBeamformer_eq_delay {N : ℕ} {c f d θt αt : ℝ} (i : Fin (2 * N + 1)) :
    tdBeamformer N d (wavenumber c f) θt αt i =
      ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((2 * Real.pi * f * tdDelay d θt αt c (ulaIndex N i) : ℝ) : ℂ)) := by
  rw [tdBeamformer_apply, tdDelay_def, wavenumber_def]
  congr 2; congr 1
  have h : (2 * Real.pi * f / c) * ((ulaIndex N i : ℝ) * d * θt -
      ((ulaIndex N i : ℝ) * d) ^ 2 * αt) =
      2 * Real.pi * f * (((ulaIndex N i : ℝ) * d * θt -
        ((ulaIndex N i : ℝ) * d) ^ 2 * αt) / c) := by ring
  rw [h]

/-- `tdBeamformer` has unit `ℓ₂` norm. -/
theorem norm_tdBeamformer (N : ℕ) (d k θt αt : ℝ) :
    ‖tdBeamformer N d k θt αt‖ = 1 := by
  refine norm_unitPhaseVec N _
    (fun i ↦ -(k * ((ulaIndex N i : ℝ) * d * θt - ((ulaIndex N i : ℝ) * d) ^ 2 * αt)))
    fun i ↦ ?_
  rw [tdBeamformer_apply]; congr 2; push_cast; ring

/-- Unit-modulus per-antenna phase-shift weights `exp (-j k_c (n d θ_p' - n² d² α_p'))`
matching the hardware PS block (`rainbow.tex:245, 289`). -/
def psPhaseShift (N : ℕ) (d kc θp αp : ℝ) : EuclideanSpace ℂ (Fin (2 * N + 1)) :=
  (WithLp.equiv 2 (Fin (2 * N + 1) → ℂ)).symm fun i ↦
    Complex.exp (-Complex.I * ((kc * ((ulaIndex N i : ℝ) * d * θp -
      ((ulaIndex N i : ℝ) * d) ^ 2 * αp) : ℝ) : ℂ))

/-- Coordinate formula for `psPhaseShift`. -/
@[simp, grind =] theorem psPhaseShift_apply (N : ℕ) (d kc θp αp : ℝ) (i : Fin (2 * N + 1)) :
    psPhaseShift N d kc θp αp i =
      Complex.exp (-Complex.I * ((kc * ((ulaIndex N i : ℝ) * d * θp -
        ((ulaIndex N i : ℝ) * d) ^ 2 * αp) : ℝ) : ℂ)) :=
  by rfl

/-- Unit-norm phase-shift beamforming vector `w^{PS}(θ_p', α_p')` as written in
`rainbow.tex:283`. -/
def psBeamformer (N : ℕ) (d kc θp αp : ℝ) : EuclideanSpace ℂ (Fin (2 * N + 1)) :=
  ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) • psPhaseShift N d kc θp αp

/-- Coordinate formula for `psBeamformer`. -/
@[simp, grind =] theorem psBeamformer_apply (N : ℕ) (d kc θp αp : ℝ) (i : Fin (2 * N + 1)) :
    psBeamformer N d kc θp αp i =
      ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((kc * ((ulaIndex N i : ℝ) * d * θp -
          ((ulaIndex N i : ℝ) * d) ^ 2 * αp) : ℝ) : ℂ)) :=
  by rfl

/-- `psBeamformer` has unit `ℓ₂` norm. -/
theorem norm_psBeamformer (N : ℕ) (d kc θp αp : ℝ) :
    ‖psBeamformer N d kc θp αp‖ = 1 := by
  refine norm_unitPhaseVec N _
    (fun i ↦ -(kc * ((ulaIndex N i : ℝ) * d * θp - ((ulaIndex N i : ℝ) * d) ^ 2 * αp)))
    fun i ↦ ?_
  rw [psBeamformer_apply]; congr 2; push_cast; ring

/-! ### 2D Array Gain Function `G(x, y)` and Hadamard Reduction -/

/-- Column-matrix view of a vector in `EuclideanSpace ℂ (Fin n)` for `Matrix.hadamard`. -/
def toColVector {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ v i

/-- Coordinate evaluation of `toColVector`. -/
@[simp, grind =] theorem toColVector_apply {n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    (i : Fin n) (j : Fin 1) : toColVector v i j = v i := by rfl

/-- Two-dimensional near-field array gain function (`rainbow.tex:296`):
`G(x, y) = (1 / N_t) * |∑_{n = -N}^N exp (i (n d x - n² d² y))|`. -/
def arrayGain (N : ℕ) (d x y : ℝ) : ℝ :=
  (1 / (antennaCount N : ℝ)) *
    ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ))‖

/-- Definitional equality for `arrayGain`. -/
theorem arrayGain_def (N : ℕ) (d x y : ℝ) :
    arrayGain N d x y =
      (1 / (antennaCount N : ℝ)) *
        ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ))‖ :=
  by rfl

/-- Exact Hadamard-product array gain identity `\eqref{eq_gain}` (`rainbow.tex:289`):
`‖((w_m^{TD} ⊙ w^{PS})^T b_m)(0, 0)‖ = G(k_m θ - k_m θ_t' - k_c θ_p', k_m α - k_m α_t' - k_c α_p')`.
-/
theorem norm_tdpsTranspose_fresnelArrayResponse (N : ℕ) (d k kc θ α θt αt θp αp : ℝ) :
    ‖(Matrix.transpose (Matrix.hadamard (toColVector (tdBeamformer N d k θt αt))
        (toColVector (psPhaseShift N d kc θp αp))) *
          toColVector (fresnelArrayResponse N d k θ α)) 0 0‖ =
      arrayGain N d (k * θ - k * θt - kc * θp) (k * α - k * αt - kc * αp) := by
  rw [Matrix.mul_apply]
  have hsum : (∑ i : Fin (2 * N + 1),
      Matrix.transpose (Matrix.hadamard (toColVector (tdBeamformer N d k θt αt))
        (toColVector (psPhaseShift N d kc θp αp))) 0 i *
          toColVector (fresnelArrayResponse N d k θ α) i 0) =
      ((1 / (antennaCount N : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I *
            (((n : ℝ) * d * (k * θ - k * θt - kc * θp) -
              (n : ℝ) ^ 2 * d ^ 2 * (k * α - k * αt - kc * αp) : ℝ) : ℂ)) := by
    have hterm : ∀ i : Fin (2 * N + 1),
        Matrix.transpose (Matrix.hadamard (toColVector (tdBeamformer N d k θt αt))
          (toColVector (psPhaseShift N d kc θp αp))) 0 i *
            toColVector (fresnelArrayResponse N d k θ α) i 0 =
        ((1 / (antennaCount N : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (((ulaIndex N i : ℝ) * d * (k * θ - k * θt - kc * θp) -
              (ulaIndex N i : ℝ) ^ 2 * d ^ 2 * (k * α - k * αt - kc * αp) : ℝ) : ℂ)) := by
      intro i
      simp only [Matrix.transpose_apply, Matrix.hadamard_apply, toColVector_apply,
        tdBeamformer_apply, psPhaseShift_apply, fresnelArrayResponse_apply]
      have hsqinv : ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) *
          ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ) =
            ((1 / (antennaCount N : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        have hNt : (0 : ℝ) ≤ (antennaCount N : ℝ) := (antennaCount_cast_pos N).le
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hNt]
      set s : ℂ := ((1 / Real.sqrt (antennaCount N : ℝ) : ℝ) : ℂ)
      set e₁ : ℂ := Complex.exp (-Complex.I * ((k * ((ulaIndex N i : ℝ) * d * θt -
        ((ulaIndex N i : ℝ) * d) ^ 2 * αt) : ℝ) : ℂ))
      set e₂ : ℂ := Complex.exp (-Complex.I * ((kc * ((ulaIndex N i : ℝ) * d * θp -
        ((ulaIndex N i : ℝ) * d) ^ 2 * αp) : ℝ) : ℂ))
      set e₃ : ℂ := Complex.exp (Complex.I * ((k * ((ulaIndex N i : ℝ) * d * θ -
        ((ulaIndex N i : ℝ) * d) ^ 2 * α) : ℝ) : ℂ))
      calc (s * e₁ * e₂) * (s * e₃) = (s * s) * (e₁ * e₂ * e₃) := by ring
        _ = ((1 / (antennaCount N : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                (((ulaIndex N i : ℝ) * d * (k * θ - k * θt - kc * θp) -
                  (ulaIndex N i : ℝ) ^ 2 * d ^ 2 * (k * α - k * αt - kc * αp) : ℝ) : ℂ)) := by
            rw [hsqinv]
            congr 1
            dsimp only [e₁, e₂, e₃]
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1; push_cast; ring
    calc ∑ i : Fin (2 * N + 1),
          Matrix.transpose (Matrix.hadamard (toColVector (tdBeamformer N d k θt αt))
            (toColVector (psPhaseShift N d kc θp αp))) 0 i *
              toColVector (fresnelArrayResponse N d k θ α) i 0
        = ∑ i : Fin (2 * N + 1), ((1 / (antennaCount N : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              (((ulaIndex N i : ℝ) * d * (k * θ - k * θt - kc * θp) -
                (ulaIndex N i : ℝ) ^ 2 * d ^ 2 * (k * α - k * αt - kc * αp) : ℝ) : ℂ)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = ((1 / (antennaCount N : ℝ) : ℝ) : ℂ) *
            ∑ i : Fin (2 * N + 1), Complex.exp (Complex.I *
              (((ulaIndex N i : ℝ) * d * (k * θ - k * θt - kc * θp) -
                (ulaIndex N i : ℝ) ^ 2 * d ^ 2 * (k * α - k * αt - kc * αp) : ℝ) : ℂ)) := by
          rw [← Finset.mul_sum]
      _ = ((1 / (antennaCount N : ℝ) : ℝ) : ℂ) *
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp (Complex.I *
              (((n : ℝ) * d * (k * θ - k * θt - kc * θp) -
                (n : ℝ) ^ 2 * d ^ 2 * (k * α - k * αt - kc * αp) : ℝ) : ℂ)) := by
          rw [sum_fin_eq_sum_Icc N fun n : ℤ ↦ Complex.exp (Complex.I *
            (((n : ℝ) * d * (k * θ - k * θt - kc * θp) -
              (n : ℝ) ^ 2 * d ^ 2 * (k * α - k * αt - kc * αp) : ℝ) : ℂ))]
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.mpr (antennaCount_cast_pos N).le), arrayGain_def]

/-- Nonnegativity of `arrayGain`. -/
theorem arrayGain_nonneg (N : ℕ) (d x y : ℝ) : 0 ≤ arrayGain N d x y := by
  rw [arrayGain_def]
  exact mul_nonneg (one_div_nonneg.mpr (antennaCount_cast_pos N).le) (norm_nonneg _)

/-- Upper bound `arrayGain N d x y ≤ 1`. -/
theorem arrayGain_le_one (N : ℕ) (d x y : ℝ) : arrayGain N d x y ≤ 1 := by
  have hNt : (0 : ℝ) < (antennaCount N : ℝ) := antennaCount_cast_pos N
  rw [arrayGain_def]
  have htri : ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ))‖ ≤
      (antennaCount N : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Complex.exp (Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ‖Complex.exp (Complex.I *
              (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_comm Complex.I]
          exact Complex.norm_exp_ofReal_mul_I _
      _ = (antennaCount N : ℝ) := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one, antennaCount_def]
          have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
          rw [hcard]
  calc (1 / (antennaCount N : ℝ)) * ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), _‖
      ≤ (1 / (antennaCount N : ℝ)) * (antennaCount N : ℝ) :=
        mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr hNt.le)
    _ = 1 := one_div_mul_cancel hNt.ne'

/-- Global maximum `arrayGain N d 0 0 = 1`. -/
@[simp, grind =] theorem arrayGain_zero_zero (N : ℕ) (d : ℝ) : arrayGain N d 0 0 = 1 := by
  have hNt : (0 : ℝ) < (antennaCount N : ℝ) := antennaCount_cast_pos N
  rw [arrayGain_def]
  simp only [mul_zero, sub_self, Complex.ofReal_zero, Complex.exp_zero,
    Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = antennaCount N := by
    rw [antennaCount_def]; omega
  rw [hcard, Complex.norm_natCast, one_div_mul_cancel hNt.ne']

/-- Symmetry `arrayGain N d (-x) y = arrayGain N d x y`. -/
theorem arrayGain_neg_left (N : ℕ) (d x y : ℝ) : arrayGain N d (-x) y = arrayGain N d x y := by
  rw [arrayGain_def, arrayGain_def]
  congr 1
  have hsum : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (Complex.I * (((n : ℝ) * d * (-x) - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ)) := by
    refine Finset.sum_bij (fun n _ ↦ -n) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun n hn ↦ ⟨-n, ?_, neg_neg n⟩) (fun n _ ↦ ?_)
    · simp only [Finset.mem_Icc] at hn ⊢; omega
    · simp only [Finset.mem_Icc] at hn ⊢; omega
    · congr 2; push_cast; ring
  rw [hsum]

/-- Symmetry `arrayGain N d x (-y) = arrayGain N d x y`. -/
theorem arrayGain_neg_right (N : ℕ) (d x y : ℝ) : arrayGain N d x (-y) = arrayGain N d x y := by
  rw [arrayGain_def, arrayGain_def]
  congr 1
  have hconj : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * (-y) : ℝ) : ℂ)) =
      starRingEnd ℂ (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Complex.I * (((n : ℝ) * d * (-x) - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  rw [hconj, Complex.norm_conj]
  have hleft := arrayGain_neg_left N d x y
  rw [arrayGain_def, arrayGain_def] at hleft
  have hNt : (1 / (antennaCount N : ℝ)) ≠ 0 :=
    one_div_ne_zero (antennaCount_cast_pos N).ne'
  exact mul_left_cancel₀ hNt hleft

/-! ### Periodicity and Global Maximizer Lattice -/

private lemma exp_sub_half_period_eq (n p q : ℤ) (hpar : (p - q) % 2 = 0)
    (d x y : ℝ) (hd : d ≠ 0) :
    Complex.exp (Complex.I * (((n : ℝ) * d * (x - (p : ℝ) * Real.pi / d) -
      (n : ℝ) ^ 2 * d ^ 2 * (y - (q : ℝ) * Real.pi / d ^ 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p - q = 2 * k := ⟨(p - q) / 2, by omega⟩
  have halg : ((n : ℝ) * d * (x - (p : ℝ) * Real.pi / d) -
      (n : ℝ) ^ 2 * d ^ 2 * (y - (q : ℝ) * Real.pi / d ^ 2) : ℝ) =
      ((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y) +
        ((n * q * (n - 1) - 2 * n * k : ℤ) : ℝ) * Real.pi := by
    have hp : (p : ℝ) = (q : ℝ) + 2 * (k : ℝ) := by exact_mod_cast (by omega : p = q + 2 * k)
    rw [hp]
    push_cast
    field_simp
    ring
  have heven : Even (n * q * (n - 1) - 2 * n * k) := by
    rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m * q * (n - 1) - n * k, ?_⟩
      rw [hm]; ring
    · refine ⟨n * q * m - n * k, ?_⟩
      have hnm : n - 1 = 2 * m := by omega
      rw [hnm]; ring
  obtain ⟨r, hr⟩ := heven
  rw [halg, Complex.ofReal_add, mul_add, Complex.exp_add]
  have h2pi : Complex.exp (Complex.I * (((((n * q * (n - 1) - 2 * n * k : ℤ) : ℝ) *
      Real.pi : ℝ) : ℂ))) = 1 := by
    rw [hr]
    have hcast : (((((r + r : ℤ) : ℝ) * Real.pi : ℝ) : ℂ)) =
        (r : ℂ) * (2 * Real.pi) := by push_cast; ring
    rw [hcast, show Complex.I * ((r : ℂ) * (2 * Real.pi)) = (r : ℂ) * (2 * Real.pi * Complex.I)
      by ring]
    exact Complex.exp_int_mul_two_pi_mul_I r
  rw [h2pi, mul_one]

/-- Half-period invariance `G(x - π / d, y - π / d²) = G(x, y)`. -/
theorem arrayGain_half_periodic (N : ℕ) {d : ℝ} (hd : d ≠ 0) (x y : ℝ) :
    arrayGain N d (x - Real.pi / d) (y - Real.pi / d ^ 2) = arrayGain N d x y := by
  rw [arrayGain_def, arrayGain_def]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simpa using exp_sub_half_period_eq n 1 1 (by decide) d x y hd

/-- Near-field 2D periodicity `G(x - 2π p / d, y - 2π q / d²) = G(x, y)` (`rainbow.tex:396`). -/
theorem arrayGain_periodic (N : ℕ) {d : ℝ} (hd : d ≠ 0) (x y : ℝ) (p q : ℤ) :
    arrayGain N d (x - 2 * (p : ℝ) * Real.pi / d) (y - 2 * (q : ℝ) * Real.pi / d ^ 2) =
      arrayGain N d x y := by
  rw [arrayGain_def, arrayGain_def]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h := exp_sub_half_period_eq n (2 * p) (2 * q) (by omega) d x y hd
  simpa [Int.cast_mul, Int.cast_ofNat, mul_assoc] using h

/-- Far-field periodicity `G(x - 2 p π / d, 0) = G(x, 0)` (`\eqref{eq_peri_far}`,
`rainbow.tex:340`). -/
theorem arrayGain_farField_periodic (N : ℕ) {d : ℝ} (hd : d ≠ 0) (x : ℝ) (p : ℤ) :
    arrayGain N d (x - 2 * (p : ℝ) * Real.pi / d) 0 = arrayGain N d x 0 := by
  simpa using arrayGain_periodic N hd x 0 p 0

/-- Dirichlet sinc function `Ξ_{N_t}(u)` defined via `AddCircle.circleDirichletKernel`
so it is smooth everywhere with `dirichletKernelSinc N (2 * k) = 1` (`rainbow.tex:336`). -/
def dirichletKernelSinc (N : ℕ) (u : ℝ) : ℝ :=
  (AddCircle.circleDirichletKernel N ((u / 2 : ℝ) : UnitAddCircle)).re / (antennaCount N : ℝ)

/-- Definitional equality for `dirichletKernelSinc`. -/
theorem dirichletKernelSinc_def (N : ℕ) (u : ℝ) :
    dirichletKernelSinc N u =
      (AddCircle.circleDirichletKernel N ((u / 2 : ℝ) : UnitAddCircle)).re /
        (antennaCount N : ℝ) := by rfl

/-- Value at `u = 0`: `dirichletKernelSinc N 0 = 1`. -/
@[simp, grind =] theorem dirichletKernelSinc_zero (N : ℕ) : dirichletKernelSinc N 0 = 1 := by
  have hNt : (0 : ℝ) < (antennaCount N : ℝ) := antennaCount_cast_pos N
  rw [dirichletKernelSinc_def]
  simp only [zero_div, QuotientAddGroup.mk_zero, AddCircle.circleDirichletKernel_zero_right,
    Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
    Complex.natCast_im, mul_zero, sub_zero, Complex.one_re, antennaCount_def]
  push_cast
  exact div_self (by positivity)

/-- Symmetry `dirichletKernelSinc N (-u) = dirichletKernelSinc N u`. -/
theorem dirichletKernelSinc_neg (N : ℕ) (u : ℝ) :
    dirichletKernelSinc N (-u) = dirichletKernelSinc N u := by
  rw [dirichletKernelSinc_def, dirichletKernelSinc_def, neg_div, QuotientAddGroup.mk_neg,
    AddCircle.circleDirichletKernel_neg]

/-- Trigonometric sum representation `dirichletKernelSinc N u = (1 / N_t) ∑_{|n| ≤ N} cos (π n u)`.
-/
theorem dirichletKernelSinc_eq_sum_cos (N : ℕ) (u : ℝ) :
    dirichletKernelSinc N u =
      (1 / (antennaCount N : ℝ)) *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.cos (Real.pi * (n : ℝ) * u) := by
  rw [dirichletKernelSinc_def, AddCircle.circleDirichletKernel_def, div_eq_mul_inv, mul_comm,
    one_div]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fourier_coe_apply]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((u / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
      ((Real.pi * (n : ℝ) * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Cleared-denominator trigonometric identity:
`N_t * sin (π u / 2) * dirichletKernelSinc N u = sin (N_t * π u / 2)`. -/
theorem mul_sin_dirichletKernelSinc (N : ℕ) (u : ℝ) :
    (antennaCount N : ℝ) * Real.sin (Real.pi * u / 2) * dirichletKernelSinc N u =
      Real.sin ((antennaCount N : ℝ) * Real.pi * u / 2) := by
  have hNt : (antennaCount N : ℝ) ≠ 0 := (antennaCount_cast_pos N).ne'
  rw [dirichletKernelSinc_def]
  have h := AddCircle.sin_mul_circleDirichletKernel_coe (T := (1 : ℝ)) N (u / 2)
  have hre := congrArg Complex.re h
  simp only [div_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    at hre
  have h1 : Real.pi * (u / 2) = Real.pi * u / 2 := by ring
  have h2 : (2 * (N : ℝ) + 1) * Real.pi * (u / 2) = (antennaCount N : ℝ) * Real.pi * u / 2 := by
    rw [antennaCount_def]; push_cast; ring
  rw [h1, h2] at hre
  calc (antennaCount N : ℝ) * Real.sin (Real.pi * u / 2) *
        ((AddCircle.circleDirichletKernel N ((u / 2 : ℝ) : UnitAddCircle)).re /
          (antennaCount N : ℝ))
      = Real.sin (Real.pi * u / 2) *
          (AddCircle.circleDirichletKernel N ((u / 2 : ℝ) : UnitAddCircle)).re := by
          field_simp [hNt]
    _ = Real.sin ((antennaCount N : ℝ) * Real.pi * u / 2) := hre

/-- Closed-form Dirichlet sinc quotient when `sin (π u / 2) ≠ 0` (`rainbow.tex:336, 1068`). -/
theorem dirichletKernelSinc_eq_sin_div (N : ℕ) {u : ℝ} (hu : Real.sin (Real.pi * u / 2) ≠ 0) :
    dirichletKernelSinc N u =
      Real.sin ((antennaCount N : ℝ) * Real.pi * u / 2) /
        ((antennaCount N : ℝ) * Real.sin (Real.pi * u / 2)) := by
  have hNt : (antennaCount N : ℝ) ≠ 0 := (antennaCount_cast_pos N).ne'
  have hfac : (antennaCount N : ℝ) * Real.sin (Real.pi * u / 2) ≠ 0 := mul_ne_zero hNt hu
  apply mul_left_cancel₀ hfac
  rw [mul_sin_dirichletKernelSinc, mul_div_cancel₀ _ hfac]

/-- Far-field array gain equals `|dirichletKernelSinc N (d x / π)|` (`rainbow.tex:334, 1068`). -/
theorem arrayGain_zero_right_eq_abs_dirichletKernelSinc (N : ℕ) (d x : ℝ) :
    arrayGain N d x 0 = |dirichletKernelSinc N (d * x / Real.pi)| := by
  rw [arrayGain_def, dirichletKernelSinc_def]
  have hNt : (0 : ℝ) < (antennaCount N : ℝ) := antennaCount_cast_pos N
  have hsum : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * 0 : ℝ) : ℂ)) =
      AddCircle.circleDirichletKernel N (((d * x / Real.pi) / 2 : ℝ) : UnitAddCircle) := by
    rw [AddCircle.circleDirichletKernel_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [fourier_coe_apply]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp
    ring
  rw [hsum]
  have him : (AddCircle.circleDirichletKernel N (((d * x / Real.pi) / 2 : ℝ) : UnitAddCircle)).im =
      0 :=
    AddCircle.circleDirichletKernel_im N _
  have hnorm : ‖AddCircle.circleDirichletKernel N (((d * x / Real.pi) / 2 : ℝ) : UnitAddCircle)‖ =
      |(AddCircle.circleDirichletKernel N (((d * x / Real.pi) / 2 : ℝ) : UnitAddCircle)).re| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, him, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  rw [hnorm, abs_div, abs_of_pos hNt]
  ring

/-- Global maximizer sufficiency: `G((a π) / d, (b π) / d²) = 1` whenever `a ≡ b (mod 2)`. -/
theorem arrayGain_eq_one_of_parity (N : ℕ) {d : ℝ} (hd : d ≠ 0) {a b : ℤ}
    (hpar : (a - b) % 2 = 0) :
    arrayGain N d ((a : ℝ) * Real.pi / d) ((b : ℝ) * Real.pi / d ^ 2) = 1 := by
  have hper : arrayGain N d (0 - (a : ℝ) * Real.pi / d) (0 - (b : ℝ) * Real.pi / d ^ 2) =
      arrayGain N d 0 0 := by
    rw [arrayGain_def, arrayGain_def]
    congr 2
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact exp_sub_half_period_eq n a b hpar d 0 0 hd
  rw [zero_sub, zero_sub, arrayGain_neg_left, arrayGain_neg_right, arrayGain_zero_zero] at hper
  exact hper

private lemma exp_eq_one_of_sum_norm_eq {N : ℕ} {f : ℤ → ℂ}
    (hf1 : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖f n‖ = 1)
    (h0 : f 0 = 1)
    (hsum : ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n‖ = (antennaCount N : ℝ)) :
    ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n = 1 := by
  have hcard : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) = (antennaCount N : ℝ) := by
    rw [Int.card_Icc, antennaCount_def]
    have hc : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [hc]
  set S : ℂ := ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n
  have hS_ne : S ≠ 0 := by
    intro h0'
    rw [h0', norm_zero] at hsum
    linarith [antennaCount_cast_pos N]
  set u : ℂ := S / (‖S‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.mpr hS_ne), div_self (norm_ne_zero_iff.mpr hS_ne)]
  have hre_sum : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (f n * starRingEnd ℂ u).re =
      (antennaCount N : ℝ) := by
    have hSu : (S * starRingEnd ℂ u).re = (antennaCount N : ℝ) := by
      simp only [u, map_div₀, Complex.conj_ofReal]
      have hmul : S * (starRingEnd ℂ S / (‖S‖ : ℂ)) =
          ((Complex.normSq S : ℝ) : ℂ) / (‖S‖ : ℂ) := by
        rw [mul_div_assoc', Complex.mul_conj]
      rw [hmul, Complex.normSq_eq_norm_sq]
      have hnorm_pos : (0 : ℝ) < ‖S‖ := norm_pos_iff.mpr hS_ne
      rw [show ((‖S‖ ^ 2 : ℝ) : ℂ) / (‖S‖ : ℂ) = ((‖S‖ : ℝ) : ℂ) by
        push_cast; field_simp [hnorm_pos.ne']]
      simpa using hsum
    rw [← hSu, Finset.sum_mul, Complex.re_sum]
  have hre_le1 : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (f n * starRingEnd ℂ u).re ≤ 1 := by
    intro n hn
    calc (f n * starRingEnd ℂ u).re ≤ ‖f n * starRingEnd ℂ u‖ := Complex.re_le_norm _
      _ = ‖f n‖ * ‖u‖ := by rw [norm_mul, Complex.norm_conj]
      _ = 1 := by rw [hf1 n hn, hu_norm, mul_one]
  have hre_eq1 : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (f n * starRingEnd ℂ u).re = 1 := by
    have hdiff_sum : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - (f n * starRingEnd ℂ u).re) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, hre_sum, sub_self]
    intro n hn
    have h0' := Finset.sum_eq_zero_iff_of_nonneg (fun k hk ↦ sub_nonneg.mpr (hre_le1 k hk)) |>.mp
      hdiff_sum n hn
    linarith
  have hterm_eq_u : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n = u := by
    intro n hn
    set w := f n * starRingEnd ℂ u
    have hw_norm : ‖w‖ = 1 := by rw [norm_mul, Complex.norm_conj, hf1 n hn, hu_norm, mul_one]
    have hw_re : w.re = 1 := hre_eq1 n hn
    have hw_im : w.im = 0 := by
      have hsq := Complex.sq_norm w
      rw [hw_norm, one_pow, Complex.normSq_apply, hw_re, one_mul] at hsq
      nlinarith
    have hw_eq1 : w = 1 := Complex.ext hw_re hw_im
    calc f n = f n * (starRingEnd ℂ u * u) := by
          have huu : starRingEnd ℂ u * u = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow,
              Complex.ofReal_one]
          rw [huu, mul_one]
      _ = w * u := by ring
      _ = u := by rw [hw_eq1, one_mul]
  have hu_eq1 : u = 1 := by
    have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp
    rw [← hterm_eq_u 0 hmem0, h0]
  intro n hn
  rw [hterm_eq_u n hn, hu_eq1]

/-- Exact characterization of global maximizers `G(x, y) = 1` for `1 ≤ N` (`N_t ≥ 3`) and `d ≠ 0`:
`G(x, y) = 1` iff `(x, y) = (a π / d, b π / d²)` with `a ≡ b (mod 2)`. -/
theorem arrayGain_eq_one_iff {N : ℕ} (hN : 1 ≤ N) {d : ℝ} (hd : d ≠ 0) (x y : ℝ) :
    arrayGain N d x y = 1 ↔
      ∃ a b : ℤ, (a - b) % 2 = 0 ∧ x = (a : ℝ) * Real.pi / d ∧
        y = (b : ℝ) * Real.pi / d ^ 2 := by
  constructor
  · intro hG
    have hNt : (antennaCount N : ℝ) ≠ 0 := (antennaCount_cast_pos N).ne'
    have hsum : ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Complex.exp (Complex.I * (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ))‖ =
        (antennaCount N : ℝ) := by
      have hG' := hG
      rw [arrayGain_def] at hG'
      have hmul : (antennaCount N : ℝ) * ((1 / (antennaCount N : ℝ)) *
          ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I *
              (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ))‖) =
          ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Complex.exp (Complex.I *
              (((n : ℝ) * d * x - (n : ℝ) ^ 2 * d ^ 2 * y : ℝ) : ℂ))‖ := by
        rw [← mul_assoc, mul_one_div_cancel hNt, one_mul]
      rw [← hmul, hG', mul_one]
    have hall := exp_eq_one_of_sum_norm_eq
      (fun n _ ↦ by rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _)
      (by simp) hsum
    have h1 : Complex.exp (Complex.I * (((d * x - d ^ 2 * y : ℝ) : ℂ))) = 1 := by
      have hm1 : (1 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp; omega
      simpa using hall 1 hm1
    have hm1 : Complex.exp (Complex.I * (((-(d * x) - d ^ 2 * y : ℝ) : ℂ))) = 1 := by
      have hmem : (-1 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp; omega
      simpa using hall (-1) hmem
    rw [Complex.exp_eq_one_iff] at h1 hm1
    obtain ⟨u, hu⟩ := h1
    obtain ⟨v, hv⟩ := hm1
    have hu_real : d * x - d ^ 2 * y = 2 * (u : ℝ) * Real.pi := by
      rw [show (u : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        ((2 * (u : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
        mul_comm Complex.I] at hu
      have him := congrArg Complex.im hu
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, add_zero, mul_one] using him
    have hv_real : -(d * x) - d ^ 2 * y = 2 * (v : ℝ) * Real.pi := by
      rw [show (v : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        ((2 * (v : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
        mul_comm Complex.I] at hv
      have him := congrArg Complex.im hv
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, add_zero, mul_one] using him
    refine ⟨u - v, -(u + v), by omega, ?_, ?_⟩
    · have hdx : d * x = ((u - v : ℤ) : ℝ) * Real.pi := by push_cast; linarith
      field_simp [hd]
      rw [mul_comm x d]; exact hdx
    · have hd2y : d ^ 2 * y = ((-(u + v) : ℤ) : ℝ) * Real.pi := by push_cast; linarith
      field_simp [hd]
      rw [mul_comm y (d ^ 2)]; exact hd2y
  · rintro ⟨a, b, hpar, rfl, rfl⟩
    exact arrayGain_eq_one_of_parity N hd hpar

/-! ### Focused Location Equations for TD-PS Beamforming -/

/-- Focused spatial direction `θ_m = θ_t' + (f_c / f) (θ_p' + 2 p)`
(`\eqref{eq_far}` / `\eqref{eq_change}`, `rainbow.tex:356, 408`). -/
def tdpsFocusAngle (fc f θt θp : ℝ) (p : ℤ) : ℝ :=
  θt + (fc / f) * (θp + 2 * (p : ℝ))

/-- Focused distance-ring parameter `α_m = α_t' + (f_c / f) (α_p' + 2 q / d)`
(`\eqref{eq_alpha}`, `rainbow.tex:409`). -/
def tdpsFocusRing (fc f d αt αp : ℝ) (q : ℤ) : ℝ :=
  αt + (fc / f) * (αp + 2 * (q : ℝ) / d)

/-- Definitional equality for `tdpsFocusAngle`. -/
theorem tdpsFocusAngle_def (fc f θt θp : ℝ) (p : ℤ) :
    tdpsFocusAngle fc f θt θp p = θt + (fc / f) * (θp + 2 * (p : ℝ)) := by rfl

/-- Definitional equality for `tdpsFocusRing`. -/
theorem tdpsFocusRing_def (fc f d αt αp : ℝ) (q : ℤ) :
    tdpsFocusRing fc f d αt αp q = αt + (fc / f) * (αp + 2 * (q : ℝ) / d) := by rfl

/-- Equivalence `k_f θ - k_f θ_t' - k_c θ_p' = 2 p π / d ↔ θ = θ_t' + (f_c / f) (θ_p' + 2 p)`
(`rainbow.tex:352–356, 408–411`). -/
theorem tdpsFocusAngle_iff_wavenumber {c fc f θ θt θp : ℝ} {p : ℤ}
    (hc : c ≠ 0) (hf : f ≠ 0) :
    wavenumber c f * θ - wavenumber c f * θt - wavenumber c fc * θp =
        2 * (p : ℝ) * Real.pi / antennaSpacing c fc ↔
      θ = tdpsFocusAngle fc f θt θp p := by
  rw [wavenumber_def, wavenumber_def, antennaSpacing_def, tdpsFocusAngle_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor <;> intro h
  · field_simp [hc, hf, hpi] at h ⊢
    nlinarith [hpi]
  · rw [h]
    field_simp [hc, hf, hpi]
    ring

/-- Equivalence `k_f α - k_f α_t' - k_c α_p' = 2 q π / d² ↔ α = α_t' + (f_c / f) (α_p' + 2 q / d)`
(`rainbow.tex:409–411`). -/
theorem tdpsFocusRing_iff_wavenumber {c fc f α αt αp : ℝ} {q : ℤ}
    (hc : c ≠ 0) (hf : f ≠ 0) :
    wavenumber c f * α - wavenumber c f * αt - wavenumber c fc * αp =
        2 * (q : ℝ) * Real.pi / antennaSpacing c fc ^ 2 ↔
      α = tdpsFocusRing fc f (antennaSpacing c fc) αt αp q := by
  rw [wavenumber_def, wavenumber_def, antennaSpacing_def, tdpsFocusRing_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor <;> intro h
  · field_simp [hc, hf, hpi] at h ⊢
    nlinarith [hpi]
  · rw [h]
    field_simp [hc, hf, hpi]
    ring

/-- At the focused location `(tdpsFocusAngle, tdpsFocusRing)`, the TD-PS array gain equals `1`. -/
theorem arrayGain_at_tdpsFocus_eq_one (N : ℕ) {c fc f θt θp αt αp : ℝ} (p q : ℤ)
    (hc : c ≠ 0) (hfc : fc ≠ 0) (hf : f ≠ 0) :
    arrayGain N (antennaSpacing c fc)
      (wavenumber c f * tdpsFocusAngle fc f θt θp p - wavenumber c f * θt - wavenumber c fc * θp)
      (wavenumber c f * tdpsFocusRing fc f (antennaSpacing c fc) αt αp q -
        wavenumber c f * αt - wavenumber c fc * αp) = 1 := by
  have hd : antennaSpacing c fc ≠ 0 := by
    rw [antennaSpacing_def]; exact div_ne_zero hc (mul_ne_zero two_pos.ne' hfc)
  have hx := (tdpsFocusAngle_iff_wavenumber (θ := tdpsFocusAngle fc f θt θp p)
    (θt := θt) (θp := θp) (p := p) hc hf).mpr rfl
  have hy := (tdpsFocusRing_iff_wavenumber
    (α := tdpsFocusRing fc f (antennaSpacing c fc) αt αp q)
    (αt := αt) (αp := αp) (q := q) hc hf).mpr rfl
  rw [hx, hy]
  simpa using arrayGain_eq_one_of_parity N hd (a := 2 * p) (b := 2 * q) (by omega)

end Papers.arxiv_2406_07989
