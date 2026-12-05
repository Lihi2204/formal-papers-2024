module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Hajji, Antti Lehikoinen, Anouar
   Belahcen, "Circulating Currents in Electric Machines: Positive Impact of The End Windings
   Length on Losses", arXiv:2411.07235 (v1), https://arxiv.org/abs/2411.07235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2411_07235.Defs
public import Papers.arxiv_2411_07235.DiagonalSystem
public import Papers.arxiv_2411_07235.Perturbation

import Mathlib.Topology.Algebra.Order.Field

/-!
# Harmonic Parseval Relation, Bundle Losses, and End-Winding Scaling

Frequency-domain RMS Parseval identities, harmonic strand and bundle Joule loss decompositions,
the fundamental lower-bound inequality $P_{CC} \ge P_{CC=0}$, the inverse-square reduction of
circulating-current losses with end-winding ratio $\alpha_w$ and overhang length $l_{EW}$, and
perturbation continuity under small off-diagonal phase impedances, formalized in Lean with
standard axioms from Section 4 of El Hajji, Lehikoinen, and Belahcen (*Circulating Currents in
Electric Machines: Positive Impact of The End Windings Length on Losses*, `arXiv:2411.07235v1`).

## Main declarations

* **Time-to-frequency Parseval RMS connection**: `rmsHarmonicPhasor`, `rmsHarmonicPhasor_def`,
  `rmsHarmonicPhasor_neg`, `normSq_rmsHarmonicPhasor_neg`,
  `sq_rmsCurrent_eq_dc_add_sum_normSq_rmsHarmonicPhasor`,
  `sq_rmsCurrent_eq_sum_normSq_rmsHarmonicPhasor`, `multiHarmonicWaveform`,
  `multiHarmonicWaveform_def`, `rmsHarmonicPhasor_multiHarmonicWaveform`,
  `sq_rmsCurrent_multiHarmonicWaveform`.
* **Harmonic strand and bundle losses**: `strandLossHarmonic`, `strandLossHarmonic_def`,
  `bundleLossHarmonic`, `bundleLossHarmonic_def`, `uniformSharingLossHarmonic`,
  `uniformSharingLossHarmonic_def`, `activeAdditionalLossHarmonic`,
  `activeAdditionalLossHarmonic_def`, `bundleLossHarmonic_eq_sum_harm`,
  `uniformSharingLossHarmonic_eq_div`, `strandLossHarmonic_nonneg`, `bundleLossHarmonic_nonneg`,
  `uniformSharingLossHarmonic_nonneg`, `activeAdditionalLossHarmonic_nonneg`,
  `sum_strandRmsCurrent_loss_eq_bundleLossHarmonic`.
* **Zero-mean cross-term cancellation and loss decomposition**:
  `sum_normSq_add_eq_of_sum_eq_zero`, `bundleLossHarmonic_diag_eq`,
  `bundleLossHarmonic_lengthScaled_eq`, `normalizedBundleLoss_diag_eq`.
* **Fundamental inequality $P_{CC} \ge P_{CC=0}$**: `bundleLossHarmonic_eq_add_deviation`,
  `uniformSharingLossHarmonic_le_bundleLossHarmonic_of_sum_eq`,
  `bundleLossHarmonic_eq_uniformSharingLossHarmonic_iff_of_sum_eq`,
  `uniformSharingLossHarmonic_eq_bundleLossHarmonic_iff_of_sum_eq`,
  `uniformSharingLossHarmonic_le_bundleLossHarmonic_diag`.
* **Positive impact of end windings (inverse-square scaling and limit)**:
  `endWinding_positive_impact_fixed_resistance`, `endWinding_positive_impact_normalized`,
  `tendsto_endWindingRatio_atTop`, `endWindingRatio_div_endWindingRatio`,
  `endWinding_positive_impact_by_length`.
* **Perturbation continuity of bundle losses**: `continuous_bundleLossHarmonic`,
  `tendsto_bundleLossHarmonic_of_tendsto_impedance`,
  `tendsto_bundleLossHarmonic_of_tendsto_diagonal_phasor`,
  `tendsto_bundleLossHarmonic_of_tendsto_diagonal`.

## Source correspondence

Corresponds to `Doc_CC_EW.tex` (`arXiv:2411.07235v1`), Section 4
(lines 400–408 and 544–625):

* Eq. (43) (line 546), Parseval RMS current identity
  $I_{RMS,j} = \sqrt{\sum_{k=1}^{N_h} |I_{j,k}|^2}$:
  `rmsHarmonicPhasor`, `rmsHarmonicPhasor_neg`, `sq_rmsCurrent_eq_sum_normSq_rmsHarmonicPhasor`,
  `multiHarmonicWaveform`, `rmsHarmonicPhasor_multiHarmonicWaveform`,
  `sq_rmsCurrent_multiHarmonicWaveform`.
* Eqs. (44)–(45) (lines 551–561), harmonic strand losses $P_{CC,j}$ and bundle losses $P_{CC}$:
  `strandLossHarmonic`, `bundleLossHarmonic`, `uniformSharingLossHarmonic`,
  `activeAdditionalLossHarmonic`, `bundleLossHarmonic_eq_sum_harm`,
  `uniformSharingLossHarmonic_eq_div`, `sum_strandRmsCurrent_loss_eq_bundleLossHarmonic`.
* Eqs. (46)–(49) (`\label{P_CC_1}`, lines 566–609), zero-mean cross-term
  cancellation $Y = 0$ and decomposition $P_{CC} = P_{CC=0} + \alpha_w^{-2} P_{\delta CC,active}$:
  `sum_normSq_add_eq_of_sum_eq_zero`, `bundleLossHarmonic_diag_eq`,
  `bundleLossHarmonic_lengthScaled_eq`, `normalizedBundleLoss_diag_eq`.
* Eq. (50) (`\label{FProperty}`, line 614), fundamental inequality $P_{CC} \ge P_{CC=0}$:
  `bundleLossHarmonic_eq_add_deviation`,
  `uniformSharingLossHarmonic_le_bundleLossHarmonic_of_sum_eq`,
  `bundleLossHarmonic_eq_uniformSharingLossHarmonic_iff_of_sum_eq`,
  `uniformSharingLossHarmonic_le_bundleLossHarmonic_diag`.
* Main Property, strict $\alpha_w^{-2}$ decrease of circulating-current
  losses toward $P_{CC=0}$ (and normalized $P_{CC} / P_{CC=0}$ toward $1$) as $\alpha_w$ and
  $l_{EW}$ increase: `endWinding_positive_impact_fixed_resistance`,
  `endWinding_positive_impact_normalized`, `tendsto_endWindingRatio_atTop`,
  `endWindingRatio_div_endWindingRatio`, `endWinding_positive_impact_by_length`.
* Section 4 Summary (generalization from diagonal impedance matrices to impedance matrices with
  negligible off-diagonal entries via continuity of matrix inversion):
  `continuous_bundleLossHarmonic`, `tendsto_bundleLossHarmonic_of_tendsto_impedance`,
  `tendsto_bundleLossHarmonic_of_tendsto_diagonal_phasor`,
  `tendsto_bundleLossHarmonic_of_tendsto_diagonal`.

## Formalization Notes

In `arXiv:2411.07235v1`, Section 2 defines $P_{\delta CC,active}$ as the additional
circulating-current losses when end windings are neglected ($l_{EW} = 0$, $\alpha_w = 1$, where
strand resistance is $R_{strd,act}$), whereas Eq. (48) (line 598) writes
$R_{strd} \sum_{k=1}^{N_h} \sum_{j=1}^{Nsh} I_{\delta,j,k}^2$ using total strand resistance
$R_{strd}$ in the underbrace for $P_{\delta CC,active}$. When $R_{strd} = \alpha_w R_{strd,act}$
scales linearly with coil length, $P_{\delta CC} = \alpha_w^{-1} P_{\delta CC,active}$ and it is
the normalized loss $P_{CC} / P_{CC=0}$ (used in Section 5) that decreases at rate $\alpha_w^{-2}$
toward $1$, whereas at fixed $R_{strd}$ the unnormalized loss $P_{CC}$ decreases at rate
$\alpha_w^{-2}$ toward $P_{CC=0}$. Both formulations are formalized below.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2411_07235

/-! ### 1. Time-to-Frequency Parseval Connection on `[0, T]` -/

section Parseval

/-- Complex RMS harmonic phasor `I_k = √2 * c_k` of a real-valued current waveform `I` over
`[0, T]`, where `c_k` is the `k`-th Fourier coefficient on `(0, T]`. -/
def rmsHarmonicPhasor {T : ℝ} (hT : 0 < T) (I : ℝ → ℝ) (k : ℤ) : ℂ :=
  (Real.sqrt 2 : ℂ) * fourierCoeffOn hT (fun t ↦ (I t : ℂ)) k

/-- Definitional equation for `rmsHarmonicPhasor`. -/
theorem rmsHarmonicPhasor_def {T : ℝ} (hT : 0 < T) (I : ℝ → ℝ) (k : ℤ) :
    rmsHarmonicPhasor hT I k =
      (Real.sqrt 2 : ℂ) * fourierCoeffOn hT (fun t ↦ (I t : ℂ)) k := rfl

/-- Conjugate symmetry `I_{-k} = star I_k` of the RMS harmonic phasors of a real waveform. -/
theorem rmsHarmonicPhasor_neg {T : ℝ} (hT : 0 < T) (I : ℝ → ℝ) (k : ℤ) :
    rmsHarmonicPhasor hT I (-k) = star (rmsHarmonicPhasor hT I k) := by
  rw [rmsHarmonicPhasor_def, rmsHarmonicPhasor_def, fourierCoeffOn_eq_integral,
    fourierCoeffOn_eq_integral, Complex.real_smul, Complex.real_smul, star_mul', star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    ← intervalIntegral.intervalIntegral_conj]
  congr 2
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, ← fourier_neg, neg_neg]

/-- Squared magnitude invariance `|I_{-k}|^2 = |I_k|^2` under harmonic index negation. -/
theorem normSq_rmsHarmonicPhasor_neg {T : ℝ} (hT : 0 < T) (I : ℝ → ℝ) (k : ℤ) :
    Complex.normSq (rmsHarmonicPhasor hT I (-k)) = Complex.normSq (rmsHarmonicPhasor hT I k) := by
  rw [rmsHarmonicPhasor_neg, Complex.star_def, Complex.normSq_conj]

private lemma normSq_rmsHarmonicPhasor_eq {T : ℝ} (hT : 0 < T) (I : ℝ → ℝ) (k : ℤ) :
    Complex.normSq (rmsHarmonicPhasor hT I k) =
      2 * Complex.normSq (fourierCoeffOn hT (fun t ↦ (I t : ℂ)) k) := by
  rw [rmsHarmonicPhasor_def, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt zero_le_two]

private lemma sum_Icc_neg_nat_eq (g : ℤ → ℝ) (hg : ∀ n : ℤ, g (-n) = g n) (Nh : ℕ) :
    ∑ n ∈ Finset.Icc (-(Nh : ℤ)) (Nh : ℤ), g n =
      g 0 + ∑ h : Fin Nh, 2 * g ((h.1 + 1 : ℕ) : ℤ) := by
  induction Nh with
  | zero =>
    simp
  | succ Nh ih =>
    have hsub : Finset.Icc (-((Nh + 1 : ℕ) : ℤ)) ((Nh + 1 : ℕ) : ℤ) =
        insert ((Nh + 1 : ℕ) : ℤ)
          (insert (-((Nh + 1 : ℕ) : ℤ)) (Finset.Icc (-(Nh : ℤ)) (Nh : ℤ))) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem1 : ((Nh + 1 : ℕ) : ℤ) ∉
        insert (-((Nh + 1 : ℕ) : ℤ)) (Finset.Icc (-(Nh : ℤ)) (Nh : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmem2 : (-((Nh + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(Nh : ℤ)) (Nh : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsub, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih, Fin.sum_univ_castSucc,
      hg ((Nh + 1 : ℕ) : ℤ)]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- DC-inclusive Parseval RMS identity on `[0, T]`: for a square-integrable real-valued current
waveform `I` with Fourier coefficients supported in `[-Nh, Nh]`, the squared RMS current equals the
squared DC Fourier coefficient plus the sum of squared magnitudes of the positive-order RMS
harmonic phasors. -/
theorem sq_rmsCurrent_eq_dc_add_sum_normSq_rmsHarmonicPhasor {T : ℝ} (hT : 0 < T)
    (I : ℝ → ℝ)
    (hL2 : MeasureTheory.MemLp (fun t ↦ (I t : ℂ)) 2
      (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    {Nh : ℕ}
    (hband : ∀ n : ℤ, Nh < n.natAbs → fourierCoeffOn hT (fun t ↦ (I t : ℂ)) n = 0) :
    (rmsCurrent T I) ^ 2 =
      Complex.normSq (fourierCoeffOn hT (fun t ↦ (I t : ℂ)) 0) +
        ∑ h : Fin Nh, Complex.normSq (rmsHarmonicPhasor hT I ((h.1 + 1 : ℕ) : ℤ)) := by
  have htsum := (hasSum_sq_fourierCoeffOn hT hL2).tsum_eq
  have hrhs : (T - 0)⁻¹ • ∫ t in (0 : ℝ)..T, ‖(I t : ℂ)‖ ^ 2 = (rmsCurrent T I) ^ 2 := by
    rw [sq_rmsCurrent_eq hT.le I, sub_zero, smul_eq_mul, one_div]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hrhs] at htsum
  simp_rw [← Complex.normSq_eq_norm_sq] at htsum
  rw [tsum_eq_sum (s := Finset.Icc (-(Nh : ℤ)) (Nh : ℤ))] at htsum
  · have hsymm : ∀ n : ℤ,
        Complex.normSq (fourierCoeffOn hT (fun t ↦ (I t : ℂ)) (-n)) =
          Complex.normSq (fourierCoeffOn hT (fun t ↦ (I t : ℂ)) n) := by
      intro n
      have hconj : fourierCoeffOn hT (fun t ↦ (I t : ℂ)) (-n) =
          starRingEnd ℂ (fourierCoeffOn hT (fun t ↦ (I t : ℂ)) n) := by
        have hneg := rmsHarmonicPhasor_neg hT I n
        simp only [rmsHarmonicPhasor_def, star_mul', Complex.star_def,
          Complex.conj_ofReal] at hneg
        exact mul_left_cancel₀
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)) hneg
      rw [hconj, Complex.normSq_conj]
    rw [← htsum, sum_Icc_neg_nat_eq _ hsymm Nh]
    simp_rw [← normSq_rmsHarmonicPhasor_eq hT I]
  · intro n hn
    have hgt : Nh < n.natAbs := by
      rw [Finset.mem_Icc] at hn
      omega
    rw [hband n hgt, Complex.normSq_zero]

/-- Parseval RMS identity on `[0, T]` for zero-mean AC waveforms: when the DC Fourier coefficient
vanishes and higher harmonics `|n| > Nh` are zero, `(rmsCurrent T I) ^ 2` equals the sum of
squared magnitudes of the RMS harmonic phasors `I_1, ..., I_{Nh}`. -/
theorem sq_rmsCurrent_eq_sum_normSq_rmsHarmonicPhasor {T : ℝ} (hT : 0 < T)
    (I : ℝ → ℝ)
    (hL2 : MeasureTheory.MemLp (fun t ↦ (I t : ℂ)) 2
      (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    {Nh : ℕ}
    (hdc : fourierCoeffOn hT (fun t ↦ (I t : ℂ)) 0 = 0)
    (hband : ∀ n : ℤ, Nh < n.natAbs → fourierCoeffOn hT (fun t ↦ (I t : ℂ)) n = 0) :
    (rmsCurrent T I) ^ 2 =
      ∑ h : Fin Nh, Complex.normSq (rmsHarmonicPhasor hT I ((h.1 + 1 : ℕ) : ℤ)) := by
  rw [sq_rmsCurrent_eq_dc_add_sum_normSq_rmsHarmonicPhasor hT I hL2 hband, hdc,
    Complex.normSq_zero, zero_add]

/-- Explicit real-valued multi-harmonic sinusoidal waveform synthesized from `Nh` RMS harmonic
phasors `Iphasor : Fin Nh → ℂ` over fundamental period `T`. -/
def multiHarmonicWaveform (T : ℝ) {Nh : ℕ} (Iphasor : Fin Nh → ℂ) (t : ℝ) : ℝ :=
  ∑ h : Fin Nh, Real.sqrt 2 *
    (Iphasor h *
      Complex.exp (2 * Real.pi * Complex.I * ((h.1 + 1 : ℕ) : ℂ) * (t : ℂ) / (T : ℂ))).re

/-- Definitional equation for `multiHarmonicWaveform`. -/
theorem multiHarmonicWaveform_def (T : ℝ) {Nh : ℕ} (Iphasor : Fin Nh → ℂ) (t : ℝ) :
    multiHarmonicWaveform T Iphasor t =
      ∑ h : Fin Nh, Real.sqrt 2 *
        (Iphasor h *
          Complex.exp (2 * Real.pi * Complex.I * ((h.1 + 1 : ℕ) : ℂ) * (t : ℂ) / (T : ℂ))).re :=
  rfl

private lemma fourier_coe_sub_zero {T : ℝ} (n : ℤ) (x : ℝ) :
    @fourier (T - 0) n (x : AddCircle (T - 0)) = @fourier T n (x : AddCircle T) := by
  simp only [fourier_coe_apply, sub_zero]

private lemma fourierCoeffOn_comp_coe {T : ℝ} (hT : 0 < T) (F : AddCircle T → ℂ) (n : ℤ) :
    fourierCoeffOn hT (fun t : ℝ ↦ F (t : AddCircle T)) n =
      @fourierCoeff T ⟨hT⟩ ℂ _ _ F n := by
  let hFact : Fact (0 < T) := ⟨hT⟩
  rw [fourierCoeffOn_eq_integral, @fourierCoeff_eq_intervalIntegral T hFact ℂ _ _ F n 0]
  simp_rw [fourier_coe_sub_zero, sub_zero, zero_add]

private lemma fourierCoeffOn_multiHarmonicWaveform {T : ℝ} (hT : 0 < T) {Nh : ℕ}
    (Iphasor : Fin Nh → ℂ) (n : ℤ) :
    fourierCoeffOn hT (fun t ↦ (multiHarmonicWaveform T Iphasor t : ℂ)) n =
      ∑ m : Fin Nh,
        (((Real.sqrt 2 : ℂ) / 2 * Iphasor m) *
            Pi.single (M := fun _ ↦ ℂ) ((m.1 + 1 : ℕ) : ℤ) (1 : ℂ) n +
          ((Real.sqrt 2 : ℂ) / 2 * starRingEnd ℂ (Iphasor m)) *
            Pi.single (M := fun _ ↦ ℂ) (-((m.1 + 1 : ℕ) : ℤ)) (1 : ℂ) n) := by
  let hFact : Fact (0 < T) := ⟨hT⟩
  let F : AddCircle T → ℂ := fun x ↦
    ∑ m : Fin Nh,
      (((Real.sqrt 2 : ℂ) / 2 * Iphasor m) * @fourier T ((m.1 + 1 : ℕ) : ℤ) x +
        ((Real.sqrt 2 : ℂ) / 2 * starRingEnd ℂ (Iphasor m)) *
          @fourier T (-((m.1 + 1 : ℕ) : ℤ)) x)
  have hfun : (fun t : ℝ ↦ (multiHarmonicWaveform T Iphasor t : ℂ)) =
      fun t : ℝ ↦ F (t : AddCircle T) := by
    ext t
    simp only [multiHarmonicWaveform_def, Complex.ofReal_sum, Complex.ofReal_mul, F]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : Complex.exp
        (2 * ↑Real.pi * Complex.I * ((m.1 + 1 : ℕ) : ℂ) * (t : ℂ) / (T : ℂ)) =
        @fourier T ((m.1 + 1 : ℕ) : ℤ) (t : AddCircle T) := by
      rw [fourier_coe_apply]
      simp only [Int.cast_natCast]
    rw [hexp, Complex.re_eq_add_conj, map_mul, ← fourier_neg]
    ring
  rw [hfun, fourierCoeffOn_comp_coe hT F n]
  have hsum := @fourierCoeff.sum T hFact ℂ _ _ (Fin Nh) Finset.univ
    (fun m x ↦
      ((Real.sqrt 2 : ℂ) / 2 * Iphasor m) * @fourier T ((m.1 + 1 : ℕ) : ℤ) x +
        ((Real.sqrt 2 : ℂ) / 2 * starRingEnd ℂ (Iphasor m)) *
          @fourier T (-((m.1 + 1 : ℕ) : ℤ)) x)
    (fun m _ ↦ by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact (continuous_const.mul (map_continuous _)).add (continuous_const.mul (map_continuous _)))
  have hF_eq : F = ∑ m ∈ Finset.univ, fun x : AddCircle T ↦
      ((Real.sqrt 2 : ℂ) / 2 * Iphasor m) * @fourier T ((m.1 + 1 : ℕ) : ℤ) x +
        ((Real.sqrt 2 : ℂ) / 2 * starRingEnd ℂ (Iphasor m)) *
          @fourier T (-((m.1 + 1 : ℕ) : ℤ)) x := by
    ext x
    simp [F]
  rw [hF_eq, hsum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hadd := @fourierCoeff.add T hFact ℂ _ _
    (fun x ↦ ((Real.sqrt 2 : ℂ) / 2 * Iphasor m) * @fourier T ((m.1 + 1 : ℕ) : ℤ) x)
    (fun x ↦ ((Real.sqrt 2 : ℂ) / 2 * starRingEnd ℂ (Iphasor m)) *
      @fourier T (-((m.1 + 1 : ℕ) : ℤ)) x)
    (Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (map_continuous _)) (HasCompactSupport.of_compactSpace _))
    (Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (map_continuous _)) (HasCompactSupport.of_compactSpace _))
  have hfun_add :
      (fun x : AddCircle T ↦
        ((Real.sqrt 2 : ℂ) / 2 * Iphasor m) * @fourier T ((m.1 + 1 : ℕ) : ℤ) x +
          ((Real.sqrt 2 : ℂ) / 2 * starRingEnd ℂ (Iphasor m)) *
            @fourier T (-((m.1 + 1 : ℕ) : ℤ)) x) =
      (fun x ↦ ((Real.sqrt 2 : ℂ) / 2 * Iphasor m) * @fourier T ((m.1 + 1 : ℕ) : ℤ) x) +
        (fun x ↦ ((Real.sqrt 2 : ℂ) / 2 * starRingEnd ℂ (Iphasor m)) *
          @fourier T (-((m.1 + 1 : ℕ) : ℤ)) x) := rfl
  rw [hfun_add, hadd, Pi.add_apply,
    @fourierCoeff.const_mul T hFact (@fourier T ((m.1 + 1 : ℕ) : ℤ))
      ((Real.sqrt 2 : ℂ) / 2 * Iphasor m) n,
    @fourierCoeff.const_mul T hFact (@fourier T (-((m.1 + 1 : ℕ) : ℤ)))
      ((Real.sqrt 2 : ℂ) / 2 * starRingEnd ℂ (Iphasor m)) n,
    congrFun (@fourierCoeff_fourier T hFact ((m.1 + 1 : ℕ) : ℤ)) n,
    congrFun (@fourierCoeff_fourier T hFact (-((m.1 + 1 : ℕ) : ℤ))) n]

/-- Extracting the `h`-th RMS harmonic phasor from `multiHarmonicWaveform T Iphasor` recovers
`Iphasor h` identically. -/
theorem rmsHarmonicPhasor_multiHarmonicWaveform {T : ℝ} (hT : 0 < T) {Nh : ℕ}
    (Iphasor : Fin Nh → ℂ) (h : Fin Nh) :
    rmsHarmonicPhasor hT (multiHarmonicWaveform T Iphasor) ((h.1 + 1 : ℕ) : ℤ) = Iphasor h := by
  rw [rmsHarmonicPhasor_def, fourierCoeffOn_multiHarmonicWaveform hT Iphasor ((h.1 + 1 : ℕ) : ℤ)]
  rw [Finset.sum_eq_single h]
  · have hne : ((h.1 + 1 : ℕ) : ℤ) ≠ -((h.1 + 1 : ℕ) : ℤ) := by omega
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_one, mul_zero, add_zero]
    have hsq : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = 1 := by
      have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
      calc (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2)
          = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2 := by ring
        _ = (2 : ℂ) / 2 := by rw [h2]
        _ = 1 := div_self two_ne_zero
    rw [← mul_assoc, hsq, one_mul]
  · intro m _ hmh
    have h1 : ((h.1 + 1 : ℕ) : ℤ) ≠ ((m.1 + 1 : ℕ) : ℤ) := by
      intro heq
      apply hmh
      ext
      omega
    have h2 : ((h.1 + 1 : ℕ) : ℤ) ≠ -((m.1 + 1 : ℕ) : ℤ) := by omega
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, mul_zero, mul_zero, add_zero]
  · intro hmem
    exact absurd (Finset.mem_univ h) hmem

/-- Exact RMS value of `multiHarmonicWaveform T Iphasor`: the squared RMS current equals the sum
of squared magnitudes of the harmonic phasors `Iphasor h`. -/
theorem sq_rmsCurrent_multiHarmonicWaveform {T : ℝ} (hT : 0 < T) {Nh : ℕ}
    (Iphasor : Fin Nh → ℂ) :
    (rmsCurrent T (multiHarmonicWaveform T Iphasor)) ^ 2 =
      ∑ h : Fin Nh, Complex.normSq (Iphasor h) := by
  have hcont : Continuous (fun t : ℝ ↦ (multiHarmonicWaveform T Iphasor t : ℂ)) := by
    simp only [multiHarmonicWaveform_def]
    refine Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun h _ ↦ ?_)
    refine continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul ?_))
    exact Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).div_const _)
  have hL2 : MeasureTheory.MemLp (fun t ↦ (multiHarmonicWaveform T Iphasor t : ℂ)) 2
      (MeasureTheory.volume.restrict (Set.Ioc 0 T)) :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
        ((hcont.norm.pow 2).intervalIntegrable 0 T))
  have hdc : fourierCoeffOn hT (fun t ↦ (multiHarmonicWaveform T Iphasor t : ℂ)) 0 = 0 := by
    rw [fourierCoeffOn_multiHarmonicWaveform hT Iphasor 0]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have h1 : (0 : ℤ) ≠ ((m.1 + 1 : ℕ) : ℤ) := by omega
    have h2 : (0 : ℤ) ≠ -((m.1 + 1 : ℕ) : ℤ) := by omega
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, mul_zero, mul_zero, add_zero]
  have hband : ∀ n : ℤ, Nh < n.natAbs →
      fourierCoeffOn hT (fun t ↦ (multiHarmonicWaveform T Iphasor t : ℂ)) n = 0 := by
    intro n hn
    rw [fourierCoeffOn_multiHarmonicWaveform hT Iphasor n]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm : m.1 < Nh := m.2
    have h1 : n ≠ ((m.1 + 1 : ℕ) : ℤ) := by omega
    have h2 : n ≠ -((m.1 + 1 : ℕ) : ℤ) := by omega
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, mul_zero, mul_zero, add_zero]
  rw [sq_rmsCurrent_eq_sum_normSq_rmsHarmonicPhasor hT
    (multiHarmonicWaveform T Iphasor) hL2 hdc hband]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [rmsHarmonicPhasor_multiHarmonicWaveform hT Iphasor h]

end Parseval

/-! ### 2. Harmonic Strand and Bundle Joule Losses -/

section HarmonicLosses

/-- Harmonic Joule loss `P_{CC,j} = R_{strd} * ∑_h |I_{j,h}|^2` in a single strand `j`. -/
def strandLossHarmonic (Rstrd : ℝ) {Nh : ℕ} (I : Fin Nh → ℂ) : ℝ :=
  Rstrd * ∑ h : Fin Nh, Complex.normSq (I h)

/-- Definitional equation for `strandLossHarmonic`. -/
theorem strandLossHarmonic_def (Rstrd : ℝ) {Nh : ℕ} (I : Fin Nh → ℂ) :
    strandLossHarmonic Rstrd I = Rstrd * ∑ h : Fin Nh, Complex.normSq (I h) := rfl

/-- Total harmonic Joule loss `P_{CC} = ∑_j P_{CC,j}` across all `Nsh` parallel strands in the
phase bundle. -/
def bundleLossHarmonic (Rstrd : ℝ) {Nsh Nh : ℕ} (I : Fin Nh → Fin Nsh → ℂ) : ℝ :=
  ∑ j : Fin Nsh, strandLossHarmonic Rstrd (fun h ↦ I h j)

/-- Definitional equation for `bundleLossHarmonic`. -/
theorem bundleLossHarmonic_def (Rstrd : ℝ) {Nsh Nh : ℕ} (I : Fin Nh → Fin Nsh → ℂ) :
    bundleLossHarmonic Rstrd I = ∑ j : Fin Nsh, strandLossHarmonic Rstrd (fun h ↦ I h j) := rfl

/-- Reference bundle Joule loss `P_{CC=0}` occurring when the bundle current is shared uniformly
across all `Nsh` parallel strands without circulating currents. -/
def uniformSharingLossHarmonic (Rstrd : ℝ) (Nsh : ℕ) {Nh : ℕ} (Ibundle : Fin Nh → ℂ) : ℝ :=
  Rstrd * ∑ h : Fin Nh, ∑ _ : Fin Nsh, Complex.normSq (Ibundle h / (Nsh : ℂ))

/-- Definitional equation for `uniformSharingLossHarmonic`. -/
theorem uniformSharingLossHarmonic_def (Rstrd : ℝ) (Nsh : ℕ) {Nh : ℕ} (Ibundle : Fin Nh → ℂ) :
    uniformSharingLossHarmonic Rstrd Nsh Ibundle =
      Rstrd * ∑ h : Fin Nh, ∑ _ : Fin Nsh, Complex.normSq (Ibundle h / (Nsh : ℂ)) := rfl

/-- Additional harmonic Joule loss `P_{\delta CC,active}` generated by circulating current phasors
`Iδ` at active-part resistance `R_{strd,act}` (corresponding to negligible end windings). -/
def activeAdditionalLossHarmonic (RstrdAct : ℝ) {Nsh Nh : ℕ}
    (Iδ : Fin Nh → Fin Nsh → ℂ) : ℝ :=
  RstrdAct * ∑ h : Fin Nh, ∑ j : Fin Nsh, Complex.normSq (Iδ h j)

/-- Definitional equation for `activeAdditionalLossHarmonic`. -/
theorem activeAdditionalLossHarmonic_def (RstrdAct : ℝ) {Nsh Nh : ℕ}
    (Iδ : Fin Nh → Fin Nsh → ℂ) :
    activeAdditionalLossHarmonic RstrdAct Iδ =
      RstrdAct * ∑ h : Fin Nh, ∑ j : Fin Nsh, Complex.normSq (Iδ h j) := rfl

/-- Swapping the strand and harmonic summation order in `bundleLossHarmonic`. -/
theorem bundleLossHarmonic_eq_sum_harm (Rstrd : ℝ) {Nsh Nh : ℕ} (I : Fin Nh → Fin Nsh → ℂ) :
    bundleLossHarmonic Rstrd I =
      Rstrd * ∑ h : Fin Nh, ∑ j : Fin Nsh, Complex.normSq (I h j) := by
  rw [bundleLossHarmonic_def]
  simp_rw [strandLossHarmonic_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Simplified form `P_{CC=0} = (R_{strd} * ∑_h |I_{bundle,h}|^2) / N_{sh}` for `N_{sh} ≠ 0`. -/
theorem uniformSharingLossHarmonic_eq_div (Rstrd : ℝ) {Nsh Nh : ℕ} (hN : Nsh ≠ 0)
    (Ibundle : Fin Nh → ℂ) :
    uniformSharingLossHarmonic Rstrd Nsh Ibundle =
      (Rstrd * ∑ h : Fin Nh, Complex.normSq (Ibundle h)) / (Nsh : ℝ) := by
  have hN_ne : (Nsh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [uniformSharingLossHarmonic_def, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Complex.normSq_div, Complex.normSq_natCast]
  field_simp [hN_ne]

/-- Nonnegativity of `strandLossHarmonic` for nonnegative strand resistance. -/
theorem strandLossHarmonic_nonneg {Rstrd : ℝ} (hR : 0 ≤ Rstrd) {Nh : ℕ} (I : Fin Nh → ℂ) :
    0 ≤ strandLossHarmonic Rstrd I :=
  mul_nonneg hR (Finset.sum_nonneg fun h _ ↦ Complex.normSq_nonneg (I h))

/-- Nonnegativity of `bundleLossHarmonic` for nonnegative strand resistance. -/
theorem bundleLossHarmonic_nonneg {Rstrd : ℝ} (hR : 0 ≤ Rstrd) {Nsh Nh : ℕ}
    (I : Fin Nh → Fin Nsh → ℂ) :
    0 ≤ bundleLossHarmonic Rstrd I :=
  Finset.sum_nonneg fun j _ ↦ strandLossHarmonic_nonneg hR (fun h ↦ I h j)

/-- Nonnegativity of `uniformSharingLossHarmonic` for nonnegative strand resistance. -/
theorem uniformSharingLossHarmonic_nonneg {Rstrd : ℝ} (hR : 0 ≤ Rstrd) (Nsh : ℕ) {Nh : ℕ}
    (Ibundle : Fin Nh → ℂ) :
    0 ≤ uniformSharingLossHarmonic Rstrd Nsh Ibundle :=
  mul_nonneg hR
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

/-- Nonnegativity of `activeAdditionalLossHarmonic` for nonnegative active resistance. -/
theorem activeAdditionalLossHarmonic_nonneg {RstrdAct : ℝ} (hR : 0 ≤ RstrdAct) {Nsh Nh : ℕ}
    (Iδ : Fin Nh → Fin Nsh → ℂ) :
    0 ≤ activeAdditionalLossHarmonic RstrdAct Iδ :=
  mul_nonneg hR
    (Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (Iδ h j))

/-- Equivalence between time-domain total strand RMS Joule losses and frequency-domain
`bundleLossHarmonic` for zero-mean bandlimited strand current waveforms. -/
theorem sum_strandRmsCurrent_loss_eq_bundleLossHarmonic {T Rstrd : ℝ} (hT : 0 < T)
    {Nsh Nh : ℕ} (I : Fin Nsh → ℝ → ℝ)
    (hL2 : ∀ j : Fin Nsh, MeasureTheory.MemLp (fun t ↦ (I j t : ℂ)) 2
      (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hdc : ∀ j : Fin Nsh, fourierCoeffOn hT (fun t ↦ (I j t : ℂ)) 0 = 0)
    (hband : ∀ j : Fin Nsh, ∀ n : ℤ, Nh < n.natAbs →
      fourierCoeffOn hT (fun t ↦ (I j t : ℂ)) n = 0) :
    ∑ j : Fin Nsh, Rstrd * (strandRmsCurrent T I j) ^ 2 =
      bundleLossHarmonic Rstrd
        (fun (h : Fin Nh) (j : Fin Nsh) ↦ rmsHarmonicPhasor hT (I j) ((h.1 + 1 : ℕ) : ℤ)) := by
  rw [bundleLossHarmonic_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [strandRmsCurrent_def, strandLossHarmonic_def,
    sq_rmsCurrent_eq_sum_normSq_rmsHarmonicPhasor hT (I j) (hL2 j) (hdc j) (hband j)]

end HarmonicLosses

/-! ### 3. Zero-Mean Cross-Term Cancellation and Exact Loss Decomposition -/

section LossDecomposition

/-- Pythagorean identity for complex vectors with zero mean: when `∑ j, b j = 0`, the cross
terms in `∑ j, |a + b j|^2` vanish identically. -/
theorem sum_normSq_add_eq_of_sum_eq_zero {Nsh : ℕ} (a : ℂ) {b : Fin Nsh → ℂ}
    (hb : ∑ j : Fin Nsh, b j = 0) :
    ∑ j : Fin Nsh, Complex.normSq (a + b j) =
      ∑ _ : Fin Nsh, Complex.normSq a + ∑ j : Fin Nsh, Complex.normSq (b j) := by
  have hre : ∑ j : Fin Nsh, (b j).re = 0 := by
    rw [← Complex.re_sum, hb, Complex.zero_re]
  have him : ∑ j : Fin Nsh, (b j).im = 0 := by
    rw [← Complex.im_sum, hb, Complex.zero_im]
  have hterm : ∀ j : Fin Nsh,
      Complex.normSq (a + b j) =
        Complex.normSq a + Complex.normSq (b j) + 2 * (a.re * (b j).re + a.im * (b j).im) := by
    intro j
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, hre, him]
  ring

/-- Exact diagonal-impedance bundle loss decomposition
`P_{CC} = P_{CC=0} + α_w^{-2} * P_{\delta CC,active}` at fixed strand resistance `R_{strd}`. -/
theorem bundleLossHarmonic_diag_eq (Rstrd αw : ℝ) {Nsh Nh : ℕ} (hN : Nsh ≠ 0) (hα : αw ≠ 0)
    (Zact : Fin Nh → ℂ) (ω : ℂ) (harm : Fin Nh → ℕ) (Ibundle : Fin Nh → ℂ)
    (φA : Fin Nh → Fin Nsh → ℂ) :
    bundleLossHarmonic Rstrd
        (fun h j ↦ strandCurrentPhasor Nsh (αw : ℂ) (Zact h) ω (harm h) (Ibundle h) (φA h) j) =
      uniformSharingLossHarmonic Rstrd Nsh Ibundle +
        (1 / αw ^ 2) * activeAdditionalLossHarmonic Rstrd
          (fun h j ↦ circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j) := by
  have hN_ne : (Nsh : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [bundleLossHarmonic_eq_sum_harm, uniformSharingLossHarmonic_def,
    activeAdditionalLossHarmonic_def]
  have hharm : ∀ h : Fin Nh,
      ∑ j : Fin Nsh, Complex.normSq
          (strandCurrentPhasor Nsh (αw : ℂ) (Zact h) ω (harm h) (Ibundle h) (φA h) j) =
        ∑ _ : Fin Nsh, Complex.normSq (Ibundle h / (Nsh : ℂ)) +
          (1 / αw ^ 2) * ∑ j : Fin Nsh, Complex.normSq
            (circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j) := by
    intro h
    have hb0 : ∑ j : Fin Nsh,
        (αw : ℂ)⁻¹ * circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j = 0 := by
      simp only [circulatingCurrentPhasor_def, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hN_ne, sub_self, mul_zero]
    simp_rw [strandCurrentPhasor_def]
    rw [sum_normSq_add_eq_of_sum_eq_zero (Ibundle h / (Nsh : ℂ)) hb0]
    congr 1
    have hinv : Complex.normSq (αw : ℂ)⁻¹ = 1 / αw ^ 2 := by
      rw [Complex.normSq_inv, Complex.normSq_ofReal]
      field_simp [hα]
    simp_rw [Complex.normSq_mul, hinv, ← Finset.mul_sum]
  simp_rw [hharm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Length-scaled bundle loss decomposition when total strand resistance scales with the
end-winding ratio `R_{strd} = α_w * R_{strd,act}`:
`P_{CC} = α_w * P_{CC=0,act} + α_w^{-1} * P_{\delta CC,active}`. -/
theorem bundleLossHarmonic_lengthScaled_eq {Rstrd RstrdAct αw : ℝ} {Nsh Nh : ℕ}
    (hN : Nsh ≠ 0) (hα : αw ≠ 0) (hR : Rstrd = αw * RstrdAct)
    (Zact : Fin Nh → ℂ) (ω : ℂ) (harm : Fin Nh → ℕ) (Ibundle : Fin Nh → ℂ)
    (φA : Fin Nh → Fin Nsh → ℂ) :
    bundleLossHarmonic Rstrd
        (fun h j ↦ strandCurrentPhasor Nsh (αw : ℂ) (Zact h) ω (harm h) (Ibundle h) (φA h) j) =
      αw * uniformSharingLossHarmonic RstrdAct Nsh Ibundle +
        (1 / αw) * activeAdditionalLossHarmonic RstrdAct
          (fun h j ↦ circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j) := by
  rw [bundleLossHarmonic_diag_eq Rstrd αw hN hα Zact ω harm Ibundle φA, hR,
    uniformSharingLossHarmonic_def, uniformSharingLossHarmonic_def,
    activeAdditionalLossHarmonic_def, activeAdditionalLossHarmonic_def]
  have hmul : αw * (1 / αw ^ 2) = 1 / αw := by
    field_simp [hα]
  calc (αw * RstrdAct) * ∑ h : Fin Nh, ∑ _ : Fin Nsh, Complex.normSq (Ibundle h / (Nsh : ℂ)) +
        (1 / αw ^ 2) * ((αw * RstrdAct) * ∑ h : Fin Nh, ∑ j : Fin Nsh,
          Complex.normSq (circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j))
      = αw * (RstrdAct * ∑ h : Fin Nh, ∑ _ : Fin Nsh, Complex.normSq (Ibundle h / (Nsh : ℂ))) +
          (αw * (1 / αw ^ 2)) * (RstrdAct * ∑ h : Fin Nh, ∑ j : Fin Nsh,
            Complex.normSq (circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j)) := by
        ring
    _ = αw * (RstrdAct * ∑ h : Fin Nh, ∑ _ : Fin Nsh, Complex.normSq (Ibundle h / (Nsh : ℂ))) +
          (1 / αw) * (RstrdAct * ∑ h : Fin Nh, ∑ j : Fin Nsh,
            Complex.normSq (circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j)) := by
        rw [hmul]

/-- Normalized bundle loss identity `P_{CC} / P_{CC=0} = 1 + α_w^{-2} * (P_{\delta CC,active} /
P_{CC=0,act})` under resistance scaling `R_{strd} = α_w * R_{strd,act}`. -/
theorem normalizedBundleLoss_diag_eq {Rstrd RstrdAct αw : ℝ} {Nsh Nh : ℕ}
    (hN : Nsh ≠ 0) (hα : αw ≠ 0) (hR : Rstrd = αw * RstrdAct)
    (Zact : Fin Nh → ℂ) (ω : ℂ) (harm : Fin Nh → ℕ) (Ibundle : Fin Nh → ℂ)
    (φA : Fin Nh → Fin Nsh → ℂ)
    (hunif : uniformSharingLossHarmonic RstrdAct Nsh Ibundle ≠ 0) :
    bundleLossHarmonic Rstrd
        (fun h j ↦ strandCurrentPhasor Nsh (αw : ℂ) (Zact h) ω (harm h) (Ibundle h) (φA h) j) /
        uniformSharingLossHarmonic Rstrd Nsh Ibundle =
      1 + (1 / αw ^ 2) * (activeAdditionalLossHarmonic RstrdAct
        (fun h j ↦ circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j) /
        uniformSharingLossHarmonic RstrdAct Nsh Ibundle) := by
  rw [bundleLossHarmonic_lengthScaled_eq hN hα hR Zact ω harm Ibundle φA]
  have hunif_scaled : uniformSharingLossHarmonic Rstrd Nsh Ibundle =
      αw * uniformSharingLossHarmonic RstrdAct Nsh Ibundle := by
    rw [hR, uniformSharingLossHarmonic_def, uniformSharingLossHarmonic_def, mul_assoc]
  rw [hunif_scaled]
  field_simp [hα, hunif]

end LossDecomposition

/-! ### 4. Fundamental Inequality `P_{CC} ≥ P_{CC=0}` -/

section FundamentalInequality

/-- General Pythagorean bundle loss decomposition for any strand current distribution `I`
satisfying Kirchhoff's current law `∑ j, I h j = Ibundle h` at every harmonic `h`. -/
theorem bundleLossHarmonic_eq_add_deviation (Rstrd : ℝ) {Nsh Nh : ℕ} (hN : Nsh ≠ 0)
    (Ibundle : Fin Nh → ℂ) (I : Fin Nh → Fin Nsh → ℂ)
    (hsum : ∀ h : Fin Nh, ∑ j : Fin Nsh, I h j = Ibundle h) :
    bundleLossHarmonic Rstrd I =
      uniformSharingLossHarmonic Rstrd Nsh Ibundle +
        activeAdditionalLossHarmonic Rstrd (fun h j ↦ I h j - Ibundle h / (Nsh : ℂ)) := by
  have hN_ne : (Nsh : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [bundleLossHarmonic_eq_sum_harm, uniformSharingLossHarmonic_def,
    activeAdditionalLossHarmonic_def]
  have hharm : ∀ h : Fin Nh,
      ∑ j : Fin Nsh, Complex.normSq (I h j) =
        ∑ _ : Fin Nsh, Complex.normSq (Ibundle h / (Nsh : ℂ)) +
          ∑ j : Fin Nsh, Complex.normSq (I h j - Ibundle h / (Nsh : ℂ)) := by
    intro h
    have hb0 : ∑ j : Fin Nsh, (I h j - Ibundle h / (Nsh : ℂ)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ hN_ne, sub_self]
    rw [← sum_normSq_add_eq_of_sum_eq_zero (Ibundle h / (Nsh : ℂ)) hb0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_sub_cancel]
  simp_rw [hharm, Finset.sum_add_distrib]
  ring

/-- Fundamental inequality `P_{CC} ≥ P_{CC=0}` for any strand current distribution satisfying
Kirchhoff's current law `∑ j, I h j = Ibundle h`, without assuming diagonal impedance. -/
theorem uniformSharingLossHarmonic_le_bundleLossHarmonic_of_sum_eq {Rstrd : ℝ} (hR : 0 ≤ Rstrd)
    {Nsh Nh : ℕ} (hN : Nsh ≠ 0) (Ibundle : Fin Nh → ℂ) (I : Fin Nh → Fin Nsh → ℂ)
    (hsum : ∀ h : Fin Nh, ∑ j : Fin Nsh, I h j = Ibundle h) :
    uniformSharingLossHarmonic Rstrd Nsh Ibundle ≤ bundleLossHarmonic Rstrd I := by
  rw [bundleLossHarmonic_eq_add_deviation Rstrd hN Ibundle I hsum]
  exact le_add_of_nonneg_right (activeAdditionalLossHarmonic_nonneg hR _)

/-- Equality characterization in `P_{CC} ≥ P_{CC=0}`: for strictly positive strand resistance
`0 < Rstrd`, `P_{CC} = P_{CC=0}` holds iff every strand carries the exact uniform-sharing
current `Ibundle h / Nsh` at every harmonic. -/
theorem bundleLossHarmonic_eq_uniformSharingLossHarmonic_iff_of_sum_eq {Rstrd : ℝ}
    (hR : 0 < Rstrd) {Nsh Nh : ℕ} (hN : Nsh ≠ 0) (Ibundle : Fin Nh → ℂ)
    (I : Fin Nh → Fin Nsh → ℂ)
    (hsum : ∀ h : Fin Nh, ∑ j : Fin Nsh, I h j = Ibundle h) :
    bundleLossHarmonic Rstrd I = uniformSharingLossHarmonic Rstrd Nsh Ibundle ↔
      ∀ h : Fin Nh, ∀ j : Fin Nsh, I h j = Ibundle h / (Nsh : ℂ) := by
  rw [bundleLossHarmonic_eq_add_deviation Rstrd hN Ibundle I hsum, add_eq_left,
    activeAdditionalLossHarmonic_def, mul_eq_zero, or_iff_right hR.ne']
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _]
  refine ⟨fun hall h j ↦ ?_, fun hunif h _ ↦ ?_⟩
  · have hh := hall h (Finset.mem_univ h)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _] at hh
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hh j (Finset.mem_univ j)))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hunif h j, sub_self, Complex.normSq_zero]

/-- Symmetric orientation of `bundleLossHarmonic_eq_uniformSharingLossHarmonic_iff_of_sum_eq`. -/
theorem uniformSharingLossHarmonic_eq_bundleLossHarmonic_iff_of_sum_eq {Rstrd : ℝ}
    (hR : 0 < Rstrd) {Nsh Nh : ℕ} (hN : Nsh ≠ 0) (Ibundle : Fin Nh → ℂ)
    (I : Fin Nh → Fin Nsh → ℂ)
    (hsum : ∀ h : Fin Nh, ∑ j : Fin Nsh, I h j = Ibundle h) :
    uniformSharingLossHarmonic Rstrd Nsh Ibundle = bundleLossHarmonic Rstrd I ↔
      ∀ h : Fin Nh, ∀ j : Fin Nsh, I h j = Ibundle h / (Nsh : ℂ) :=
  eq_comm.trans
    (bundleLossHarmonic_eq_uniformSharingLossHarmonic_iff_of_sum_eq hR hN Ibundle I hsum)

/-- Fundamental inequality `P_{CC} ≥ P_{CC=0}` specialized to closed-form diagonal-impedance
strand currents. -/
theorem uniformSharingLossHarmonic_le_bundleLossHarmonic_diag {Rstrd : ℝ} (hR : 0 ≤ Rstrd)
    (αw : ℝ) {Nsh Nh : ℕ} (hN : Nsh ≠ 0) (Zact : Fin Nh → ℂ) (ω : ℂ)
    (harm : Fin Nh → ℕ) (Ibundle : Fin Nh → ℂ) (φA : Fin Nh → Fin Nsh → ℂ) :
    uniformSharingLossHarmonic Rstrd Nsh Ibundle ≤
      bundleLossHarmonic Rstrd
        (fun h j ↦ strandCurrentPhasor Nsh (αw : ℂ) (Zact h) ω (harm h) (Ibundle h) (φA h) j) :=
  uniformSharingLossHarmonic_le_bundleLossHarmonic_of_sum_eq hR hN Ibundle _
    fun h ↦ sum_strandCurrentPhasor_eq hN (αw : ℂ) (Zact h) ω (harm h) (Ibundle h) (φA h)

end FundamentalInequality

/-! ### 5. Positive Impact of End Windings: Inverse-Square Decrease and Asymptotic Limit -/

section PositiveImpact

private lemma inv_sq_strictAntiOn_pos {αw₁ αw₂ : ℝ} (hα₁ : 0 < αw₁) (hα₁₂ : αw₁ < αw₂) :
    1 / αw₂ ^ 2 < 1 / αw₁ ^ 2 :=
  one_div_lt_one_div_of_lt (sq_pos_of_pos hα₁)
    (pow_lt_pow_left₀ hα₁₂ hα₁.le two_ne_zero)

private lemma tendsto_one_div_sq_atTop :
    Filter.Tendsto (fun αw : ℝ ↦ 1 / αw ^ 2) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun αw : ℝ ↦ (αw⁻¹) ^ 2) Filter.atTop (nhds ((0 : ℝ) ^ 2)) :=
    tendsto_inv_atTop_zero.pow 2
  simpa only [one_div, inv_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h1

/-- Positive impact of end-winding ratio `α_w` at fixed strand resistance `R_{strd}`: when
circulating-current losses are strictly positive, increasing `α_w` strictly decreases `P_{CC}`,
the excess loss `P_{CC} - P_{CC=0}` scales inversely with `α_w^2`, and `P_{CC} → P_{CC=0}` as
`α_w → ∞`. -/
theorem endWinding_positive_impact_fixed_resistance {Rstrd αw₁ αw₂ : ℝ} {Nsh Nh : ℕ}
    (hN : Nsh ≠ 0) (hR : 0 < Rstrd) (hα₁ : 0 < αw₁) (hα₁₂ : αw₁ < αw₂)
    (Zact : Fin Nh → ℂ) (ω : ℂ) (harm : Fin Nh → ℕ) (Ibundle : Fin Nh → ℂ)
    (φA : Fin Nh → Fin Nsh → ℂ)
    (hδ : 0 < activeAdditionalLossHarmonic Rstrd
      (fun h j ↦ circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j)) :
    let I : ℝ → Fin Nh → Fin Nsh → ℂ := fun αw h j ↦
      strandCurrentPhasor Nsh (αw : ℂ) (Zact h) ω (harm h) (Ibundle h) (φA h) j
    bundleLossHarmonic Rstrd (I αw₂) < bundleLossHarmonic Rstrd (I αw₁) ∧
      (bundleLossHarmonic Rstrd (I αw₁) - uniformSharingLossHarmonic Rstrd Nsh Ibundle) /
        (bundleLossHarmonic Rstrd (I αw₂) - uniformSharingLossHarmonic Rstrd Nsh Ibundle) =
        (αw₂ / αw₁) ^ 2 ∧
      Filter.Tendsto (fun αw : ℝ ↦ bundleLossHarmonic Rstrd (I αw)) Filter.atTop
        (nhds (uniformSharingLossHarmonic Rstrd Nsh Ibundle)) := by
  have hα₂ : 0 < αw₂ := lt_trans hα₁ hα₁₂
  let I : ℝ → Fin Nh → Fin Nsh → ℂ := fun αw h j ↦
    strandCurrentPhasor Nsh (αw : ℂ) (Zact h) ω (harm h) (Ibundle h) (φA h) j
  let Iδ : Fin Nh → Fin Nsh → ℂ := fun h j ↦
    circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j
  have hsum_pos : 0 < ∑ h : Fin Nh, ∑ j : Fin Nsh, Complex.normSq (Iδ h j) :=
    pos_of_mul_pos_right hδ hR.le
  have heq₁ := bundleLossHarmonic_diag_eq Rstrd αw₁ hN hα₁.ne' Zact ω harm Ibundle φA
  have heq₂ := bundleLossHarmonic_diag_eq Rstrd αw₂ hN hα₂.ne' Zact ω harm Ibundle φA
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [I]
    rw [heq₁, heq₂, activeAdditionalLossHarmonic_def]
    have hstep := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right (inv_sq_strictAntiOn_pos hα₁ hα₁₂) hsum_pos) hR
    linarith
  · dsimp only [I]
    rw [heq₁, heq₂, add_sub_cancel_left, add_sub_cancel_left]
    have hPδ_ne : activeAdditionalLossHarmonic Rstrd Iδ ≠ 0 := hδ.ne'
    have hα₁_ne : αw₁ ≠ 0 := hα₁.ne'
    have hα₂_ne : αw₂ ≠ 0 := hα₂.ne'
    change ((1 / αw₁ ^ 2) * activeAdditionalLossHarmonic Rstrd Iδ) /
      ((1 / αw₂ ^ 2) * activeAdditionalLossHarmonic Rstrd Iδ) = (αw₂ / αw₁) ^ 2
    field_simp [hPδ_ne, hα₁_ne, hα₂_ne]
  · have hlim : Filter.Tendsto
        (fun αw : ℝ ↦ uniformSharingLossHarmonic Rstrd Nsh Ibundle +
          (1 / αw ^ 2) * activeAdditionalLossHarmonic Rstrd Iδ)
        Filter.atTop (nhds (uniformSharingLossHarmonic Rstrd Nsh Ibundle)) := by
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_sq_atTop.mul_const _)
    refine Filter.Tendsto.congr' ?_ hlim
    refine (Filter.eventually_gt_atTop (0 : ℝ)).mono fun αw hα ↦ ?_
    exact (bundleLossHarmonic_diag_eq Rstrd αw hN hα.ne' Zact ω harm Ibundle φA).symm

/-- Positive impact of end-winding ratio `α_w` on normalized bundle losses `P_{CC} / P_{CC=0}`
under coil-length resistance scaling `R_{strd} = α_w * R_{strd,act}`: `P_{CC} / P_{CC=0}` strictly
decreases with `α_w`, its excess `(P_{CC} / P_{CC=0}) - 1` scales inversely with `α_w^2`, and
`P_{CC} / P_{CC=0} → 1` as `α_w → ∞`. -/
theorem endWinding_positive_impact_normalized {RstrdAct αw₁ αw₂ : ℝ} {Nsh Nh : ℕ}
    (hN : Nsh ≠ 0) (hα₁ : 0 < αw₁) (hα₁₂ : αw₁ < αw₂)
    (Zact : Fin Nh → ℂ) (ω : ℂ) (harm : Fin Nh → ℕ) (Ibundle : Fin Nh → ℂ)
    (φA : Fin Nh → Fin Nsh → ℂ)
    (hP0 : 0 < uniformSharingLossHarmonic RstrdAct Nsh Ibundle)
    (hPδ : 0 < activeAdditionalLossHarmonic RstrdAct
      (fun h j ↦ circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j)) :
    let I : ℝ → Fin Nh → Fin Nsh → ℂ := fun αw h j ↦
      strandCurrentPhasor Nsh (αw : ℂ) (Zact h) ω (harm h) (Ibundle h) (φA h) j
    let normLoss : ℝ → ℝ := fun αw ↦
      bundleLossHarmonic (αw * RstrdAct) (I αw) /
        uniformSharingLossHarmonic (αw * RstrdAct) Nsh Ibundle
    normLoss αw₂ < normLoss αw₁ ∧
      (normLoss αw₁ - 1) / (normLoss αw₂ - 1) = (αw₂ / αw₁) ^ 2 ∧
      Filter.Tendsto normLoss Filter.atTop (nhds 1) := by
  have hα₂ : 0 < αw₂ := lt_trans hα₁ hα₁₂
  let Iδ : Fin Nh → Fin Nsh → ℂ := fun h j ↦
    circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j
  let C : ℝ := activeAdditionalLossHarmonic RstrdAct Iδ /
    uniformSharingLossHarmonic RstrdAct Nsh Ibundle
  have hC : 0 < C := div_pos hPδ hP0
  have heq₁ := normalizedBundleLoss_diag_eq hN hα₁.ne' rfl Zact ω harm Ibundle φA hP0.ne'
  have heq₂ := normalizedBundleLoss_diag_eq hN hα₂.ne' rfl Zact ω harm Ibundle φA hP0.ne'
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [heq₁, heq₂]
    linarith [mul_lt_mul_of_pos_right (inv_sq_strictAntiOn_pos hα₁ hα₁₂) hC]
  · dsimp only
    rw [heq₁, heq₂, add_sub_cancel_left, add_sub_cancel_left]
    have hC_ne : C ≠ 0 := hC.ne'
    have hα₁_ne : αw₁ ≠ 0 := hα₁.ne'
    have hα₂_ne : αw₂ ≠ 0 := hα₂.ne'
    change ((1 / αw₁ ^ 2) * C) / ((1 / αw₂ ^ 2) * C) = (αw₂ / αw₁) ^ 2
    field_simp [hC_ne, hα₁_ne, hα₂_ne]
  · have hlim : Filter.Tendsto (fun αw : ℝ ↦ 1 + (1 / αw ^ 2) * C) Filter.atTop (nhds 1) := by
      simpa only [zero_mul, add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_sq_atTop.mul_const C)
    refine Filter.Tendsto.congr' ?_ hlim
    refine (Filter.eventually_gt_atTop (0 : ℝ)).mono fun αw hα ↦ ?_
    exact (normalizedBundleLoss_diag_eq hN hα.ne' rfl Zact ω harm Ibundle φA hP0.ne').symm

/-- For strictly positive active core length `lActive`, the end-winding ratio
`endWindingRatio lActive lEW` diverges to `+∞` as the overhang length `lEW → +∞`. -/
theorem tendsto_endWindingRatio_atTop {lActive : ℝ} (hla : 0 < lActive) :
    Filter.Tendsto (endWindingRatio lActive) Filter.atTop Filter.atTop := by
  have heq : endWindingRatio lActive = fun lEW : ℝ ↦ 1 + lEW * lActive⁻¹ := by
    funext lEW
    rw [endWindingRatio_eq_one_add hla.ne', div_eq_mul_inv]
  rw [heq]
  exact Filter.tendsto_atTop_add_const_left Filter.atTop 1
    (Filter.Tendsto.atTop_mul_const (inv_pos.mpr hla) Filter.tendsto_id)

/-- Ratio of end-winding ratios `α_w(l_{EW,2}) / α_w(l_{EW,1}) = (l_{active} + l_{EW,2}) /
(l_{active} + l_{EW,1})` for `0 < l_{active}`. -/
theorem endWindingRatio_div_endWindingRatio {lActive lEW₁ lEW₂ : ℝ} (hla : 0 < lActive) :
    endWindingRatio lActive lEW₂ / endWindingRatio lActive lEW₁ =
      (lActive + lEW₂) / (lActive + lEW₁) := by
  have hla_ne : lActive ≠ 0 := hla.ne'
  rw [endWindingRatio_eq_one_add hla_ne lEW₂, endWindingRatio_eq_one_add hla_ne lEW₁]
  by_cases hsum : lActive + lEW₁ = 0
  · have h1 : lEW₁ = -lActive := by linarith
    have hden : 1 + lEW₁ / lActive = 0 := by
      rw [h1, neg_div, div_self hla_ne, add_neg_cancel]
    rw [hsum, hden, div_zero, div_zero]
  · field_simp [hla_ne, hsum]

/-- Positive impact of end-winding overhang length `l_{EW}` on normalized bundle losses
`P_{CC} / P_{CC=0}` at fixed active core length `0 < l_{active}`: increasing `l_{EW}` strictly
decreases `P_{CC} / P_{CC=0}`, the normalized excess loss scales inversely with
`endWindingRatio lActive lEW ^ 2` (equivalently `((l_{active} + l_{EW}) / l_{active})^2`), and
`P_{CC} / P_{CC=0} → 1` as `l_{EW} → ∞`. -/
theorem endWinding_positive_impact_by_length {RstrdAct lActive lEW₁ lEW₂ : ℝ} {Nsh Nh : ℕ}
    (hN : Nsh ≠ 0) (hla : 0 < lActive) (hl₁ : 0 ≤ lEW₁) (hl₁₂ : lEW₁ < lEW₂)
    (Zact : Fin Nh → ℂ) (ω : ℂ) (harm : Fin Nh → ℕ) (Ibundle : Fin Nh → ℂ)
    (φA : Fin Nh → Fin Nsh → ℂ)
    (hP0 : 0 < uniformSharingLossHarmonic RstrdAct Nsh Ibundle)
    (hPδ : 0 < activeAdditionalLossHarmonic RstrdAct
      (fun h j ↦ circulatingCurrentPhasor Nsh (Zact h) ω (harm h) (φA h) j)) :
    let I : ℝ → Fin Nh → Fin Nsh → ℂ := fun lEW h j ↦
      strandCurrentPhasor Nsh (endWindingRatio lActive lEW : ℂ)
        (Zact h) ω (harm h) (Ibundle h) (φA h) j
    let normLoss : ℝ → ℝ := fun lEW ↦
      bundleLossHarmonic (endWindingRatio lActive lEW * RstrdAct) (I lEW) /
        uniformSharingLossHarmonic (endWindingRatio lActive lEW * RstrdAct) Nsh Ibundle
    normLoss lEW₂ < normLoss lEW₁ ∧
      (normLoss lEW₁ - 1) / (normLoss lEW₂ - 1) =
        (endWindingRatio lActive lEW₂ / endWindingRatio lActive lEW₁) ^ 2 ∧
      Filter.Tendsto normLoss Filter.atTop (nhds 1) := by
  have hα₁ : 0 < endWindingRatio lActive lEW₁ := endWindingRatio_pos hla hl₁
  have hα₁₂ : endWindingRatio lActive lEW₁ < endWindingRatio lActive lEW₂ :=
    endWindingRatio_strictMono_lEW hla hl₁₂
  obtain ⟨hdec, hrat, hlim⟩ := endWinding_positive_impact_normalized hN hα₁ hα₁₂
    Zact ω harm Ibundle φA hP0 hPδ
  exact ⟨hdec, hrat, hlim.comp (tendsto_endWindingRatio_atTop hla)⟩

end PositiveImpact

/-! ### 6. Perturbation Continuity of Bundle Losses -/

section PerturbationContinuity

/-- Continuity of the multi-harmonic bundle loss functional `bundleLossHarmonic Rstrd` with
respect to the strand current phasors `I : Fin Nh → Fin Nsh → ℂ`. -/
theorem continuous_bundleLossHarmonic (Rstrd : ℝ) {Nsh Nh : ℕ} :
    Continuous (@bundleLossHarmonic Rstrd Nsh Nh) := by
  have heq : (@bundleLossHarmonic Rstrd Nsh Nh) =
      fun I ↦ Rstrd * ∑ h : Fin Nh, ∑ j : Fin Nsh, Complex.normSq (I h j) := by
    funext I
    exact bundleLossHarmonic_eq_sum_harm Rstrd I
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun h _ ↦ ?_)
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply h))

/-- Convergence of perturbed harmonic bundle losses when `ZA t h → Z₀ h` along a filter `l`
for every harmonic `h`, provided `IsUnit (Z₀ h).det` and `totalAdmittance (Z₀ h) ≠ 0`. -/
theorem tendsto_bundleLossHarmonic_of_tendsto_impedance {α : Type*} {l : Filter α}
    {Nsh Nh : ℕ} (Rstrd : ℝ) {ZA : α → Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ}
    {Z₀ : Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hZA : ∀ h : Fin Nh, Filter.Tendsto (fun t ↦ ZA t h) l (nhds (Z₀ h)))
    (hdet : ∀ h : Fin Nh, IsUnit (Z₀ h).det)
    (hadm : ∀ h : Fin Nh, totalAdmittance (Z₀ h) ≠ 0)
    (φA : Fin Nh → Fin Nsh → ℂ) (Ibundle : Fin Nh → ℂ) (ω : ℂ) (harm : Fin Nh → ℕ) :
    Filter.Tendsto
      (fun t ↦ bundleLossHarmonic Rstrd (fun h j ↦
        ((harmonicSystemMatrix (ZA t h))⁻¹ *ᵥ
          harmonicRhsVec (φA h) (Ibundle h) ω (harm h)) (Sum.inl j)))
      l (nhds (bundleLossHarmonic Rstrd (fun h j ↦
        ((harmonicSystemMatrix (Z₀ h))⁻¹ *ᵥ
          harmonicRhsVec (φA h) (Ibundle h) ω (harm h)) (Sum.inl j)))) := by
  have hsol :=
    (tendsto_multiHarmonic_solution_of_tendsto_impedance hZA hdet hadm φA Ibundle ω harm).2
  have hcur : Filter.Tendsto
      (fun t (h : Fin Nh) (j : Fin Nsh) ↦
        ((harmonicSystemMatrix (ZA t h))⁻¹ *ᵥ
          harmonicRhsVec (φA h) (Ibundle h) ω (harm h)) (Sum.inl j))
      l (nhds (fun (h : Fin Nh) (j : Fin Nsh) ↦
        ((harmonicSystemMatrix (Z₀ h))⁻¹ *ᵥ
          harmonicRhsVec (φA h) (Ibundle h) ω (harm h)) (Sum.inl j))) := by
    rw [tendsto_pi_nhds]
    intro h
    rw [tendsto_pi_nhds]
    intro j
    exact (continuous_apply (Sum.inl j)).continuousAt.tendsto.comp (hsol h)
  exact (continuous_bundleLossHarmonic Rstrd).continuousAt.tendsto.comp hcur

private lemma diagonal_const_eq_diagImpedanceMatrix (Nsh : ℕ) (z : ℂ) :
    (Matrix.diagonal fun _ : Fin Nsh ↦ z) = diagImpedanceMatrix Nsh z := by
  ext i j
  rw [Matrix.diagonal_apply, diagImpedanceMatrix_apply]

private lemma inv_harmonicSystemMatrix_diag_rhs_inl {Nsh : ℕ} (hN : Nsh ≠ 0) {αw Zact : ℂ}
    (hα : αw ≠ 0) (hZ : Zact ≠ 0) (φA : Fin Nsh → ℂ) (Ibundle ω : ℂ) (k : ℕ) (j : Fin Nsh) :
    ((harmonicSystemMatrix (diagImpedanceMatrix Nsh (αw * Zact)))⁻¹ *ᵥ
      harmonicRhsVec φA Ibundle ω k) (Sum.inl j) =
      strandCurrentPhasor Nsh αw Zact ω k Ibundle φA j := by
  have hsol : harmonicSystemMatrix (diagImpedanceMatrix Nsh (αw * Zact)) *ᵥ
      harmonicUnknownVec (strandCurrentPhasor Nsh αw Zact ω k Ibundle φA)
        (potentialDiffPhasor Nsh αw Zact ω k Ibundle φA) =
      harmonicRhsVec φA Ibundle ω k :=
    (harmonicSystem_diag_mulVec_eq_iff hN hα hZ _ _ φA Ibundle ω k).mpr ⟨rfl, rfl⟩
  have hunit := isUnit_diagHarmonicSystemMatrix_det hN hα hZ
  have hinv := (harmonicSystem_mulVec_unique_of_isUnit_det hunit _ _).mp hsol
  rw [← hinv, harmonicUnknownVec_def, Sum.elim_inl]

/-- Convergence of perturbed harmonic bundle losses to the closed-form diagonal bundle loss as
off-diagonal entries of `ZA t h` vanish (`ZA t h → Matrix.diagonal (fun _ ↦ strandImpedance ...)`).
-/
theorem tendsto_bundleLossHarmonic_of_tendsto_diagonal_phasor {α : Type*} {l : Filter α}
    {Nsh Nh : ℕ} (hN : Nsh ≠ 0) {Rstrd Lstrd ω : ℝ} (hR : 0 < Rstrd) (harm : Fin Nh → ℕ)
    {ZA : α → Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hZA : ∀ h : Fin Nh, Filter.Tendsto (fun t ↦ ZA t h) l
      (nhds (Matrix.diagonal fun _ ↦ strandImpedance Rstrd Lstrd ω (harm h))))
    (φA : Fin Nh → Fin Nsh → ℂ) (Ibundle : Fin Nh → ℂ) :
    Filter.Tendsto
      (fun t ↦ bundleLossHarmonic Rstrd (fun h j ↦
        ((harmonicSystemMatrix (ZA t h))⁻¹ *ᵥ
          harmonicRhsVec (φA h) (Ibundle h) (ω : ℂ) (harm h)) (Sum.inl j)))
      l (nhds (bundleLossHarmonic Rstrd (fun h j ↦
        strandCurrentPhasor Nsh 1 (strandImpedance Rstrd Lstrd ω (harm h))
          (ω : ℂ) (harm h) (Ibundle h) (φA h) j))) := by
  let Z₀ : Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ :=
    fun h ↦ diagImpedanceMatrix Nsh (1 * strandImpedance Rstrd Lstrd ω (harm h))
  have hz : ∀ h : Fin Nh, strandImpedance Rstrd Lstrd ω (harm h) ≠ 0 :=
    fun h ↦ strandImpedance_ne_zero_of_pos_res hR Lstrd ω (harm h)
  have hZA' : ∀ h : Fin Nh, Filter.Tendsto (fun t ↦ ZA t h) l (nhds (Z₀ h)) := by
    intro h
    simpa only [Z₀, one_mul, diagonal_const_eq_diagImpedanceMatrix] using hZA h
  have hdet : ∀ h : Fin Nh, IsUnit (Z₀ h).det :=
    fun h ↦ isUnit_diagImpedanceMatrix_det Nsh (by simpa only [one_mul] using hz h)
  have hadm : ∀ h : Fin Nh, totalAdmittance (Z₀ h) ≠ 0 := by
    intro h
    have hdiag : Z₀ h =
        Matrix.diagonal (fun _ : Fin Nsh ↦ strandImpedance Rstrd Lstrd ω (harm h)) := by
      simp only [Z₀, one_mul, diagonal_const_eq_diagImpedanceMatrix]
    rw [hdiag, totalAdmittance_eq_sum]
    have hinv : (Matrix.diagonal fun _ : Fin Nsh ↦ strandImpedance Rstrd Lstrd ω (harm h))⁻¹ =
        Matrix.diagonal fun _ : Fin Nsh ↦ (strandImpedance Rstrd Lstrd ω (harm h))⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      simp [mul_inv_cancel₀ (hz h)]
    rw [hinv]
    have hsum :
        (∑ i : Fin Nsh, ∑ j : Fin Nsh,
          (Matrix.diagonal fun _ : Fin Nsh ↦ (strandImpedance Rstrd Lstrd ω (harm h))⁻¹) i j) =
          (Nsh : ℂ) * (strandImpedance Rstrd Lstrd ω (harm h))⁻¹ := by
      simp [Matrix.diagonal_apply]
    rw [hsum]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hN) (inv_ne_zero (hz h))
  have hlim := tendsto_bundleLossHarmonic_of_tendsto_impedance Rstrd hZA' hdet hadm
    φA Ibundle (ω : ℂ) harm
  have htarget :
      (fun (h : Fin Nh) (j : Fin Nsh) ↦
        ((harmonicSystemMatrix (Z₀ h))⁻¹ *ᵥ
          harmonicRhsVec (φA h) (Ibundle h) (ω : ℂ) (harm h)) (Sum.inl j)) =
      fun h j ↦ strandCurrentPhasor Nsh 1 (strandImpedance Rstrd Lstrd ω (harm h))
        (ω : ℂ) (harm h) (Ibundle h) (φA h) j := by
    ext h j
    exact inv_harmonicSystemMatrix_diag_rhs_inl hN one_ne_zero (hz h)
      (φA h) (Ibundle h) (ω : ℂ) (harm h) j
  rwa [htarget] at hlim

/-- Convergence of perturbed harmonic bundle losses to the decomposed unperturbed diagonal loss
`P_{CC=0} + α_w^{-2} * P_{\delta CC,active}` as off-diagonal entries of `ZA t h` vanish under
`R_{strd} = α_w * R_{strd,act}` and `L_{strd} = α_w * L_{strd,act}`. -/
theorem tendsto_bundleLossHarmonic_of_tendsto_diagonal {α : Type*} {l : Filter α}
    {Nsh Nh : ℕ} (hN : Nsh ≠ 0) {αw Rstrd RstrdAct Lstrd LstrdAct ω : ℝ}
    (hα : αw ≠ 0) (hRact : 0 < RstrdAct)
    (hR : Rstrd = αw * RstrdAct) (hL : Lstrd = αw * LstrdAct) (harm : Fin Nh → ℕ)
    {ZA : α → Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ}
    (hZA : ∀ h : Fin Nh, Filter.Tendsto (fun t ↦ ZA t h) l
      (nhds (Matrix.diagonal fun _ ↦ strandImpedance Rstrd Lstrd ω (harm h))))
    (φA : Fin Nh → Fin Nsh → ℂ) (Ibundle : Fin Nh → ℂ) :
    Filter.Tendsto
      (fun t ↦ bundleLossHarmonic Rstrd (fun h j ↦
        ((harmonicSystemMatrix (ZA t h))⁻¹ *ᵥ
          harmonicRhsVec (φA h) (Ibundle h) (ω : ℂ) (harm h)) (Sum.inl j)))
      l (nhds (uniformSharingLossHarmonic Rstrd Nsh Ibundle +
        (1 / αw ^ 2) * activeAdditionalLossHarmonic Rstrd (fun h j ↦
          circulatingCurrentPhasor Nsh
            (activeStrandImpedance RstrdAct LstrdAct ω (harm h)) (ω : ℂ) (harm h) (φA h) j))) := by
  let Z₀ : Fin Nh → Matrix (Fin Nsh) (Fin Nsh) ℂ :=
    fun h ↦ diagImpedanceMatrix Nsh ((αw : ℂ) * activeStrandImpedance RstrdAct LstrdAct ω (harm h))
  have hα_c : (αw : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hzact : ∀ h : Fin Nh, activeStrandImpedance RstrdAct LstrdAct ω (harm h) ≠ 0 :=
    fun h ↦ activeStrandImpedance_ne_zero_of_pos_res hRact LstrdAct ω (harm h)
  have hz : ∀ h : Fin Nh, strandImpedance Rstrd Lstrd ω (harm h) ≠ 0 := by
    intro h
    rw [strandImpedance_eq_mul_active hR hL ω (harm h)]
    exact mul_ne_zero hα_c (hzact h)
  have hZA' : ∀ h : Fin Nh, Filter.Tendsto (fun t ↦ ZA t h) l (nhds (Z₀ h)) := by
    intro h
    have heq : (Matrix.diagonal fun _ : Fin Nsh ↦ strandImpedance Rstrd Lstrd ω (harm h)) =
        Z₀ h := by
      rw [diagonal_const_eq_diagImpedanceMatrix,
        diagImpedanceMatrix_strand_eq_active Nsh hR hL ω (harm h)]
    have h1 := hZA h
    rwa [heq] at h1
  have hdet : ∀ h : Fin Nh, IsUnit (Z₀ h).det :=
    fun h ↦ isUnit_diagImpedanceMatrix_det Nsh (mul_ne_zero hα_c (hzact h))
  have hadm : ∀ h : Fin Nh, totalAdmittance (Z₀ h) ≠ 0 := by
    intro h
    have hdiag : Z₀ h =
        Matrix.diagonal (fun _ : Fin Nsh ↦ strandImpedance Rstrd Lstrd ω (harm h)) := by
      rw [diagonal_const_eq_diagImpedanceMatrix,
        diagImpedanceMatrix_strand_eq_active Nsh hR hL ω (harm h)]
    rw [hdiag, totalAdmittance_eq_sum]
    have hinv : (Matrix.diagonal fun _ : Fin Nsh ↦ strandImpedance Rstrd Lstrd ω (harm h))⁻¹ =
        Matrix.diagonal fun _ : Fin Nsh ↦ (strandImpedance Rstrd Lstrd ω (harm h))⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      simp [mul_inv_cancel₀ (hz h)]
    rw [hinv]
    have hsum :
        (∑ i : Fin Nsh, ∑ j : Fin Nsh,
          (Matrix.diagonal fun _ : Fin Nsh ↦ (strandImpedance Rstrd Lstrd ω (harm h))⁻¹) i j) =
          (Nsh : ℂ) * (strandImpedance Rstrd Lstrd ω (harm h))⁻¹ := by
      simp [Matrix.diagonal_apply]
    rw [hsum]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hN) (inv_ne_zero (hz h))
  have hlim := tendsto_bundleLossHarmonic_of_tendsto_impedance Rstrd hZA' hdet hadm
    φA Ibundle (ω : ℂ) harm
  have htarget :
      bundleLossHarmonic Rstrd (fun h j ↦
        ((harmonicSystemMatrix (Z₀ h))⁻¹ *ᵥ
          harmonicRhsVec (φA h) (Ibundle h) (ω : ℂ) (harm h)) (Sum.inl j)) =
      uniformSharingLossHarmonic Rstrd Nsh Ibundle +
        (1 / αw ^ 2) * activeAdditionalLossHarmonic Rstrd (fun h j ↦
          circulatingCurrentPhasor Nsh
            (activeStrandImpedance RstrdAct LstrdAct ω (harm h)) (ω : ℂ) (harm h) (φA h) j) := by
    have hfun : (fun (h : Fin Nh) (j : Fin Nsh) ↦
          ((harmonicSystemMatrix (Z₀ h))⁻¹ *ᵥ
            harmonicRhsVec (φA h) (Ibundle h) (ω : ℂ) (harm h)) (Sum.inl j)) =
        fun h j ↦ strandCurrentPhasor Nsh (αw : ℂ)
          (activeStrandImpedance RstrdAct LstrdAct ω (harm h))
          (ω : ℂ) (harm h) (Ibundle h) (φA h) j := by
      ext h j
      exact inv_harmonicSystemMatrix_diag_rhs_inl hN hα_c (hzact h)
        (φA h) (Ibundle h) (ω : ℂ) (harm h) j
    rw [hfun]
    exact bundleLossHarmonic_diag_eq Rstrd αw hN hα
      (fun h ↦ activeStrandImpedance RstrdAct LstrdAct ω (harm h)) (ω : ℂ) harm Ibundle φA
  rwa [htarget] at hlim

end PerturbationContinuity

end Papers.arxiv_2411_07235
