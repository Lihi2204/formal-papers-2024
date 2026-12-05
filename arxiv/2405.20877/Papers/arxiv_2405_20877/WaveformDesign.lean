module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Panagiotis Sarigiannidis, Ioannis T. Rekanos,
   George K. Karagiannidis, "Waveform Design for Over-the-Air Computing", arXiv:2405.20877 (v1),
   https://arxiv.org/abs/2405.20877v1, DOI: https://doi.org/10.1109/TWC.2025.3613838. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20877.SystemModelAndMSE
public import Papers.arxiv_2405_20877.Waveforms
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Fourier.FourierTransform
public import PaperLib.Analysis.Fourier.BandLimited

import PaperLib.Analysis.Fourier.CyclicPlancherel
import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Waveform Design Optimization and Time-Frequency Discretization

This module formalizes Section IV-A and the discretization / synchronization PMF reduction of
Section IV-B of `arXiv:2405.20877v1` under standard Lean axioms: the continuous waveform design
feasibility problem `(P3)` and its Plancherel / band-limited properties, time-frequency
discretization and zero-padding resolution, the discrete `(P4)` formulation using `ZMod.dft`, and
the discrete synchronization PMF reduction of Remark 1. For the three-hidden-layer ReLU DNN
architecture, custom loss functions, and test-time waveform averaging of Section IV-B, see
`Papers.arxiv_2405_20877.DNNWaveformDesign`.

## Main declarations

* `IsFeasibleP3`, `IsFeasibleP3.isRealBandLimited`, `plancherel_waveformEnergy`,
  `IsFeasibleP3.energy_nonneg`, `exists_feasibleP3_witness`,
  `exists_nonzero_feasibleP3_witness`: continuous waveform optimization feasibility `(P3)`, angular
  band-limited characterization, Plancherel energy identity, and nonzero smooth even witness.
* `timeStep`, `freqResolution`, `freqResolution_eq_sub`, `samplesPerPeriod`, `halfSyncGrid`,
  `zeroPaddingDuration_iff`: time/frequency grid resolution and zero-padding condition.
* `discreteReceivedSignal`, `discreteReceivedSignal_eq_receivedSignalISI`, `zeroPadWaveform`,
  `sum_norm_zeroPadWaveform_sq`, `IsFeasibleP4`, `exists_feasibleP4_witness`,
  `exists_nonconstant_feasibleP4_witness`, `discrete_plancherel_energy`, `dft_even_of_symmetric`:
  discrete ISI reception, zero-padding, `(P4)` feasibility, cyclic Plancherel identity, and
  real-even DFT reality.
* `syncGridCard`, `SyncGrid`, `discreteMultiTransmitterMSE`, `discreteSingleReceiverMSE`,
  `discreteSingleReceiverMSE_eq_discreteMultiTransmitterMSE`, `card_syncGrid_le_card_pi`,
  `card_syncGrid_lt_card_pi`: Remark 1 discrete PMF equivalence and combinatorial cardinality
  reduction from `M ^ K` to `M`.

## Source correspondence

* `arXiv:2405.20877v1` Section IV-A (`Final.tex`): Problem `(P3)`,
  Proposition 3, Problem `(P4)`, and Eq. (40).
* `arXiv:2405.20877v1` Section IV-B (`Final.tex`): Remark 1 and Eq. (43).

## Formalization Notes

None for the statements formalized here. Note that in `(P3)` and `IsFeasibleP3.isRealBandLimited`,
Mathlib's `𝓕` uses cyclic frequency `f` (`exp (-2 * π * i * t * f)`), which corresponds to
angular frequency `ξ = 2 * π * f` in `MeasureTheory.IsRealBandLimited`; hence cyclic bandwidth
`utilizedBandwidth α W` yields angular bandwidth `2 * π * utilizedBandwidth α W`.
-/

public section

noncomputable section

open MeasureTheory Filter

open scoped BigOperators

namespace Papers.arxiv_2405_20877

/-! ### Continuous Waveform Design Problem (P3) and Plancherel Energy -/

section ContinuousP3

open scoped FourierTransform InnerProductSpace ContDiff

private lemma lp_norm_sq_eq_integral_norm_sq_real (g : Lp (α := ℝ) ℂ 2 volume) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))

/-- Feasibility predicate for the continuous waveform design problem `(P3)` with symbol period `T`,
target spectral integral `E`, roll-off factor `α`, base bandwidth `W`, and ISI half-width
`halfMu`:
1. `z` embeds into `L¹(ℝ; ℂ) ∩ L²(ℝ; ℂ)` and `∫ f, ‖𝓕 z f‖ = E` (`C₁`);
2. `‖𝓕 z f‖ = 0` for all `|f| ≥ (1 + α) W` (`C₂`);
3. `z t = z (-t)` for all `0 ≤ t ≤ ((2 * halfMu + 1) * T) / 2` (`C₃`). -/
def IsFeasibleP3 (T E α W : ℝ) (halfMu : ℕ) (z : ℝ → ℝ) : Prop :=
  Integrable (fun t : ℝ ↦ (z t : ℂ)) ∧
    MemLp (fun t : ℝ ↦ (z t : ℂ)) 2 ∧
    (∫ f : ℝ, ‖𝓕 (fun t : ℝ ↦ (z t : ℂ)) f‖ = E) ∧
    (∀ f : ℝ, utilizedBandwidth α W ≤ |f| →
      ‖𝓕 (fun t : ℝ ↦ (z t : ℂ)) f‖ = 0) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ ((2 * halfMu + 1 : ℕ) : ℝ) * T / 2 → z t = z (-t))

/-- Unfolding characterization for `IsFeasibleP3`. -/
theorem isFeasibleP3_def (T E α W : ℝ) (halfMu : ℕ) (z : ℝ → ℝ) :
    IsFeasibleP3 T E α W halfMu z ↔
      Integrable (fun t : ℝ ↦ (z t : ℂ)) ∧
      MemLp (fun t : ℝ ↦ (z t : ℂ)) 2 ∧
      (∫ f : ℝ, ‖𝓕 (fun t : ℝ ↦ (z t : ℂ)) f‖ = E) ∧
      (∀ f : ℝ, utilizedBandwidth α W ≤ |f| →
        ‖𝓕 (fun t : ℝ ↦ (z t : ℂ)) f‖ = 0) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ ((2 * halfMu + 1 : ℕ) : ℝ) * T / 2 → z t = z (-t)) :=
  Iff.rfl

/-- Integrability of the complexified waveform for any `(P3)`-feasible `z`. -/
theorem IsFeasibleP3.integrable {T E α W : ℝ} {halfMu : ℕ} {z : ℝ → ℝ}
    (hz : IsFeasibleP3 T E α W halfMu z) : Integrable (fun t : ℝ ↦ (z t : ℂ)) :=
  hz.1

/-- Square-integrability (`MemLp _ 2`) of the complexified waveform for any `(P3)`-feasible `z`. -/
theorem IsFeasibleP3.memLp {T E α W : ℝ} {halfMu : ℕ} {z : ℝ → ℝ}
    (hz : IsFeasibleP3 T E α W halfMu z) : MemLp (fun t : ℝ ↦ (z t : ℂ)) 2 :=
  hz.2.1

/-- Spectral `L¹` integral constraint `∫ f, ‖𝓕 z f‖ = E` (`C₁`) of `(P3)`. -/
theorem IsFeasibleP3.energy_eq {T E α W : ℝ} {halfMu : ℕ} {z : ℝ → ℝ}
    (hz : IsFeasibleP3 T E α W halfMu z) :
    ∫ f : ℝ, ‖𝓕 (fun t : ℝ ↦ (z t : ℂ)) f‖ = E :=
  hz.2.2.1

/-- Stopband vanishing constraint `‖𝓕 z f‖ = 0` for `|f| ≥ (1 + α) W` (`C₂`) of `(P3)`. -/
theorem IsFeasibleP3.bandLimited_fourier {T E α W : ℝ} {halfMu : ℕ} {z : ℝ → ℝ}
    (hz : IsFeasibleP3 T E α W halfMu z) {f : ℝ} (hf : utilizedBandwidth α W ≤ |f|) :
    ‖𝓕 (fun t : ℝ ↦ (z t : ℂ)) f‖ = 0 :=
  hz.2.2.2.1 f hf

/-- Time-symmetry constraint `z t = z (-t)` on `[0, ((2 * halfMu + 1) * T) / 2]` (`C₃`)
of `(P3)`. -/
theorem IsFeasibleP3.even_on_window {T E α W : ℝ} {halfMu : ℕ} {z : ℝ → ℝ}
    (hz : IsFeasibleP3 T E α W halfMu z) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ ((2 * halfMu + 1 : ℕ) : ℝ) * T / 2) : z t = z (-t) :=
  hz.2.2.2.2 t ht0 ht1

/-- Every `(P3)`-feasible waveform `z` is band-limited in the sense of
`MeasureTheory.IsRealBandLimited` with angular frequency cutoff `2 * π * utilizedBandwidth α W`. -/
theorem IsFeasibleP3.isRealBandLimited {T E α W : ℝ} {halfMu : ℕ} {z : ℝ → ℝ}
    (hz : IsFeasibleP3 T E α W halfMu z) :
    MeasureTheory.IsRealBandLimited (2 * Real.pi * utilizedBandwidth α W) z := by
  rw [MeasureTheory.isRealBandLimited_iff,
    MeasureTheory.isBandLimited_iff_bochnerFourier hz.integrable hz.memLp]
  refine Filter.Eventually.of_forall fun ξ hξ ↦ ?_
  rw [Real.norm_eq_abs] at hξ
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfreq : utilizedBandwidth α W ≤ |(2 * Real.pi)⁻¹ • ξ| := by
    rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpi), inv_mul_eq_div]
    exact ((lt_div_iff₀' hpi).mpr hξ).le
  have hzero : 𝓕 (fun t : ℝ ↦ (z t : ℂ)) ((2 * Real.pi)⁻¹ • ξ) = 0 :=
    norm_eq_zero.mp (hz.bandLimited_fourier hfreq)
  rw [MeasureTheory.bochnerFourier_eq_smul_fourier, hzero, smul_zero]

/-- Any continuous `(P3)`-feasible waveform is infinitely differentiable (`ContDiff ℝ k z`) for
every `k : ℕ`. -/
theorem IsFeasibleP3.contDiff_of_continuous {T E α W : ℝ} {halfMu : ℕ} {z : ℝ → ℝ}
    (hz : IsFeasibleP3 T E α W halfMu z) (hcont : Continuous z) (k : ℕ) :
    ContDiff ℝ k z :=
  hz.isRealBandLimited.contDiff_of_continuous hcont k

/-- Any continuous `(P3)`-feasible waveform vanishes at infinity. -/
theorem IsFeasibleP3.tendsto_cocompact_of_continuous {T E α W : ℝ} {halfMu : ℕ} {z : ℝ → ℝ}
    (hz : IsFeasibleP3 T E α W halfMu z) (hcont : Continuous z) :
    Tendsto z (cocompact ℝ) (nhds 0) :=
  hz.isRealBandLimited.tendsto_cocompact_of_continuous hcont

/-- **Plancherel Energy Identity**: for any real waveform `z` whose complexification belongs to
`L¹(ℝ) ∩ L²(ℝ)`, the squared `L²` norm of its Fourier transform equals `waveformEnergy z`. -/
theorem plancherel_waveformEnergy {z : ℝ → ℝ}
    (hzInt : Integrable (fun t : ℝ ↦ (z t : ℂ)))
    (hzMem : MemLp (fun t : ℝ ↦ (z t : ℂ)) 2) :
    ∫ f : ℝ, ‖𝓕 (fun t : ℝ ↦ (z t : ℂ)) f‖ ^ 2 = waveformEnergy z := by
  have hfMem : MemLp (𝓕 (fun t : ℝ ↦ (z t : ℂ))) 2 := hzInt.memLp_fourier_two hzMem
  have hnorm : ‖hfMem.toLp (𝓕 (fun t : ℝ ↦ (z t : ℂ)))‖ =
      ‖hzMem.toLp (fun t : ℝ ↦ (z t : ℂ))‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hfMem.coeFn_toLp,
      eLpNorm_congr_ae hzMem.coeFn_toLp, hzInt.eLpNorm_fourier_two_eq hzMem]
  have hsq : ‖hfMem.toLp (𝓕 (fun t : ℝ ↦ (z t : ℂ)))‖ ^ 2 =
      ‖hzMem.toLp (fun t : ℝ ↦ (z t : ℂ))‖ ^ 2 := by
    rw [hnorm]
  rw [lp_norm_sq_eq_integral_norm_sq_real, lp_norm_sq_eq_integral_norm_sq_real] at hsq
  have hL : ∫ f : ℝ, ‖(hfMem.toLp (𝓕 (fun t : ℝ ↦ (z t : ℂ)))) f‖ ^ 2 =
      ∫ f : ℝ, ‖𝓕 (fun t : ℝ ↦ (z t : ℂ)) f‖ ^ 2 :=
    integral_congr_ae (hfMem.coeFn_toLp.mono fun f hf ↦ by dsimp only; rw [hf])
  have hR : ∫ t : ℝ, ‖(hzMem.toLp (fun t : ℝ ↦ (z t : ℂ))) t‖ ^ 2 = waveformEnergy z := by
    rw [waveformEnergy_def]
    refine integral_congr_ae (hzMem.coeFn_toLp.mono fun t ht ↦ ?_)
    dsimp only
    rw [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hL, ← hR, hsq]

/-- Plancherel energy identity specialized to any `(P3)`-feasible waveform. -/
theorem IsFeasibleP3.plancherel_waveformEnergy {T E α W : ℝ} {halfMu : ℕ} {z : ℝ → ℝ}
    (hz : IsFeasibleP3 T E α W halfMu z) :
    ∫ f : ℝ, ‖𝓕 (fun t : ℝ ↦ (z t : ℂ)) f‖ ^ 2 = waveformEnergy z :=
  Papers.arxiv_2405_20877.plancherel_waveformEnergy hz.integrable hz.memLp

/-- Any `(P3)`-feasible target spectral integral `E` is nonnegative. -/
theorem IsFeasibleP3.energy_nonneg {T E α W : ℝ} {halfMu : ℕ} {z : ℝ → ℝ}
    (hz : IsFeasibleP3 T E α W halfMu z) : 0 ≤ E := by
  rw [← hz.energy_eq]
  exact integral_nonneg fun _ ↦ norm_nonneg _

/-- The zero waveform is `(P3)`-feasible for target spectral integral `E = 0`. -/
theorem feasibleP3_zero (T α W : ℝ) (halfMu : ℕ) : IsFeasibleP3 T 0 α W halfMu 0 := by
  have hf : ∀ f : ℝ, 𝓕 (fun t : ℝ ↦ ((0 : ℝ → ℝ) t : ℂ)) f = 0 := fun f ↦ by
    simp [Real.fourier_real_eq]
  refine ⟨by simp, by simp, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · simp_rw [hf, norm_zero, integral_zero]
  · intro f _
    simp_rw [hf, norm_zero]

/-- Existence of a `(P3)`-feasible witness for `E = 0`. -/
theorem exists_feasibleP3_witness (T α W : ℝ) (halfMu : ℕ) :
    ∃ (E : ℝ) (z : ℝ → ℝ), IsFeasibleP3 T E α W halfMu z :=
  ⟨0, 0, feasibleP3_zero T α W halfMu⟩

/-- Explicit nonzero smooth real-even `(P3)`-feasible witness constructed via the inverse Fourier
transform of an even smooth compactly supported bump spectrum inside `(-B, B)` whenever
`0 < utilizedBandwidth α W`. -/
theorem exists_nonzero_feasibleP3_witness (T α W : ℝ) (halfMu : ℕ)
    (hB : 0 < utilizedBandwidth α W) :
    ∃ E : ℝ, 0 < E ∧ ∃ z : ℝ → ℝ, Continuous z ∧ z 0 ≠ 0 ∧ 0 < waveformEnergy z ∧
      IsFeasibleP3 T E α W halfMu z := by
  let B : ℝ := utilizedBandwidth α W
  let b : ContDiffBump (0 : ℝ) := ⟨B / 2, B, half_pos hB, half_lt_self hB⟩
  let φ : ℝ → ℂ := fun f ↦ (b f : ℂ)
  have hcomp : HasCompactSupport φ := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hsmooth : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp b.contDiff
  let ψ : SchwartzMap ℝ ℂ := hcomp.toSchwartzMap hsmooth
  have hψ_coe : (ψ : ℝ → ℂ) = φ := rfl
  let z : ℝ → ℝ := fun t ↦ (𝓕⁻ φ t).re
  let ψInv : SchwartzMap ℝ ℂ := 𝓕⁻ ψ
  have h_fourier_eq : ∀ t : ℝ, 𝓕 φ t = 𝓕⁻ φ t := by
    intro t
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourierInv_eq']
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun f ↦ ?_)
    dsimp only [φ]
    rw [b.neg f, RCLike.inner_apply, conj_trivial, smul_eq_mul, smul_eq_mul]
    congr 1
    congr 1
    push_cast
    ring
  have h_star : ∀ t : ℝ, star (𝓕⁻ φ t) = 𝓕 φ t := by
    intro t
    rw [Real.fourierInv_eq', Complex.star_def, ← integral_conj,
      Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun f ↦ ?_)
    dsimp only [smul_eq_mul, φ]
    rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_mul,
      Complex.conj_I, Complex.conj_ofReal, RCLike.inner_apply, conj_trivial]
    congr 1
    congr 1
    push_cast
    ring
  have hz_im : ∀ t : ℝ, (𝓕⁻ φ t).im = 0 := fun t ↦
    Complex.conj_eq_iff_im.mp ((h_star t).trans (h_fourier_eq t))
  have hz_coe : (fun t : ℝ ↦ (z t : ℂ)) = (ψInv : ℝ → ℂ) := by
    ext t
    dsimp only [ψInv]
    rw [SchwartzMap.fourierInv_coe, hψ_coe]
    exact Complex.ext rfl (hz_im t).symm
  have hz_cont : Continuous z := by
    have hcontC : Continuous (fun t : ℝ ↦ (z t : ℂ)) := by
      rw [hz_coe]
      exact ψInv.continuous
    have hz_re : (Complex.re ∘ fun t : ℝ ↦ (z t : ℂ)) = z := funext fun _ ↦ rfl
    exact hz_re ▸ Complex.continuous_re.comp hcontC
  have hz_int : Integrable (fun t : ℝ ↦ (z t : ℂ)) := by
    rw [hz_coe]
    exact ψInv.integrable
  have hz_mem : MemLp (fun t : ℝ ↦ (z t : ℂ)) 2 := by
    rw [hz_coe]
    exact ψInv.memLp 2 volume
  have hz_four : 𝓕 (fun t : ℝ ↦ (z t : ℂ)) = φ := by
    rw [hz_coe]
    dsimp only [ψInv]
    rw [← SchwartzMap.fourier_coe, FourierInvPair.fourier_fourierInv_eq ψ, hψ_coe]
  have hz_even : ∀ t : ℝ, z t = z (-t) := by
    intro t
    have hneg : 𝓕⁻ φ (-t) = 𝓕⁻ φ t := by
      rw [Real.fourierInv_eq_fourier_neg, neg_neg, h_fourier_eq]
    exact congrArg Complex.re hneg.symm
  have hb_int : Integrable (fun f : ℝ ↦ b f) :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hE_eq : (∫ f : ℝ, ‖𝓕 (fun t : ℝ ↦ (z t : ℂ)) f‖) = ∫ f : ℝ, b f := by
    rw [hz_four]
    refine integral_congr_ae (.of_forall fun f ↦ ?_)
    dsimp only [φ]
    rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
  let E : ℝ := ∫ f : ℝ, b f
  have hIcc_pos : 0 < ∫ f in Metric.closedBall (0 : ℝ) (B / 2), b f := by
    have hconst : ∫ _ in Metric.closedBall (0 : ℝ) (B / 2), (1 : ℝ) = B := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_closedBall (half_pos hB).le]
      linarith
    have hset : ∫ f in Metric.closedBall (0 : ℝ) (B / 2), b f =
        ∫ _ in Metric.closedBall (0 : ℝ) (B / 2), (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_closedBall fun f hf ↦ b.one_of_mem_closedBall hf
    rw [hset, hconst]
    exact hB
  have hE_pos : 0 < E :=
    lt_of_lt_of_le hIcc_pos (setIntegral_le_integral hb_int (.of_forall b.nonneg'))
  have hz0 : z 0 = E := by
    dsimp only [z]
    rw [Real.fourierInv_eq']
    have h0 : (fun f : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪f, 0⟫_ℝ) * Complex.I) • φ f) =
        fun f : ℝ ↦ ((b f : ℝ) : ℂ) := by
      ext f
      simp [φ]
    rw [h0]
    exact (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hb_int)).symm
  have hz_energy_pos : 0 < waveformEnergy z := by
    rw [← plancherel_waveformEnergy hz_int hz_mem, hz_four]
    have hsq_eq : (fun f : ℝ ↦ ‖φ f‖ ^ 2) = fun f : ℝ ↦ (b f) ^ 2 := by
      ext f
      dsimp only [φ]
      rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
    have hsq_int : Integrable (fun f : ℝ ↦ (b f) ^ 2) :=
      (hb_int.bdd_mul b.continuous.aestronglyMeasurable
        (.of_forall fun f ↦ by simpa [Real.norm_of_nonneg b.nonneg] using b.le_one)).congr
        (.of_forall fun f ↦ (sq (b f)).symm)
    have hIcc_sq : ∫ f in Metric.closedBall (0 : ℝ) (B / 2), (b f) ^ 2 = B := by
      have hset : ∫ f in Metric.closedBall (0 : ℝ) (B / 2), (b f) ^ 2 =
          ∫ _ in Metric.closedBall (0 : ℝ) (B / 2), (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_closedBall fun f hf ↦ by
          rw [b.one_of_mem_closedBall hf, one_pow]
      rw [hset, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_closedBall (half_pos hB).le]
      linarith
    rw [hsq_eq]
    exact lt_of_lt_of_le (by rwa [hIcc_sq])
      (setIntegral_le_integral hsq_int (.of_forall fun f ↦ sq_nonneg (b f)))
  refine ⟨E, hE_pos, z, hz_cont, ?_, hz_energy_pos, hz_int, hz_mem, hE_eq, ?_, ?_⟩
  · rw [hz0]
    exact hE_pos.ne'
  · intro f hf
    rw [hz_four]
    have hdist : b.rOut ≤ dist f 0 := by simpa [b, Real.dist_eq] using hf
    simp [φ, b.zero_of_le_dist hdist]
  · intro t _ _
    exact hz_even t

end ContinuousP3

/-! ### Time/Frequency Discretization and Zero-Padding Resolution -/

section Discretization

/-- Time discretization step `Δt = (2 * halfMu + 1) * T / (Ns - 1)` when `Ns` samples span
`2 * halfMu + 1` symbol periods of duration `T`. -/
def timeStep (halfMu Ns : ℕ) (T : ℝ) : ℝ :=
  ((2 * halfMu + 1 : ℕ) : ℝ) * T / ((Ns - 1 : ℕ) : ℝ)

/-- Definitional unfolding of `timeStep`. -/
theorem timeStep_def (halfMu Ns : ℕ) (T : ℝ) :
    timeStep halfMu Ns T = ((2 * halfMu + 1 : ℕ) : ℝ) * T / ((Ns - 1 : ℕ) : ℝ) := by
  unfold timeStep
  rfl

/-- `timeStep` is nonnegative whenever `0 ≤ T`. -/
theorem timeStep_nonneg (halfMu Ns : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ timeStep halfMu Ns T := by
  rw [timeStep_def]
  positivity

/-- `timeStep` is strictly positive whenever `1 < Ns` and `0 < T`. -/
theorem timeStep_pos {halfMu Ns : ℕ} (hNs : 1 < Ns) {T : ℝ} (hT : 0 < T) :
    0 < timeStep halfMu Ns T := by
  rw [timeStep_def]
  have hden : (0 : ℝ) < ((Ns - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Frequency resolution `Δf = 1 / (Ns * Δt)` of an `Ns`-point DFT with time step `Δt`. -/
def freqResolution (halfMu Ns : ℕ) (T : ℝ) : ℝ :=
  1 / ((Ns : ℝ) * timeStep halfMu Ns T)

/-- Definitional unfolding of `freqResolution`. -/
theorem freqResolution_def (halfMu Ns : ℕ) (T : ℝ) :
    freqResolution halfMu Ns T = 1 / ((Ns : ℝ) * timeStep halfMu Ns T) := by
  unfold freqResolution
  rfl

/-- Exact decomposition `Δf = 1 / ((2 * halfMu + 1) * T) - 1 / ((2 * halfMu + 1) * T * Ns)`
for the `Ns`-point DFT frequency step. -/
theorem freqResolution_eq_sub {halfMu Ns : ℕ} (hNs : 1 < Ns) {T : ℝ} (hT : T ≠ 0) :
    freqResolution halfMu Ns T =
      1 / (((2 * halfMu + 1 : ℕ) : ℝ) * T) -
        1 / (((2 * halfMu + 1 : ℕ) : ℝ) * T * (Ns : ℝ)) := by
  rw [freqResolution_def, timeStep_def]
  have hNs_ne : (Ns : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMu_ne : ((2 * halfMu + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSub : ((Ns - 1 : ℕ) : ℝ) = (Ns : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Ns), Nat.cast_one]
  have hSub_ne : (Ns : ℝ) - 1 ≠ 0 := by
    rw [← hSub]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [hSub]
  field_simp

/-- Number of discrete time samples per symbol period `T`: `(Ns - 1) / (2 * halfMu + 1)`. -/
def samplesPerPeriod (halfMu Ns : ℕ) : ℕ :=
  (Ns - 1) / (2 * halfMu + 1)

/-- Definitional unfolding of `samplesPerPeriod`. -/
theorem samplesPerPeriod_def (halfMu Ns : ℕ) :
    samplesPerPeriod halfMu Ns = (Ns - 1) / (2 * halfMu + 1) := by
  unfold samplesPerPeriod
  rfl

/-- Half-width `(Ns - 1) / (2 * (2 * halfMu + 1))` of the discrete synchronization grid
`[-T / 2, T / 2]`. -/
def halfSyncGrid (halfMu Ns : ℕ) : ℕ :=
  (Ns - 1) / (2 * (2 * halfMu + 1))

/-- Definitional unfolding of `halfSyncGrid`. -/
theorem halfSyncGrid_def (halfMu Ns : ℕ) :
    halfSyncGrid halfMu Ns = (Ns - 1) / (2 * (2 * halfMu + 1)) := by
  unfold halfSyncGrid
  rfl

/-- When `(2 * halfMu + 1)` divides `Ns - 1` and `1 < Ns`, multiplying `samplesPerPeriod` by
`timeStep` recovers the symbol period `T`. -/
theorem samplesPerPeriod_mul_timeStep {halfMu Ns : ℕ} (hNs : 1 < Ns)
    (hdvd : 2 * halfMu + 1 ∣ Ns - 1) (T : ℝ) :
    (samplesPerPeriod halfMu Ns : ℝ) * timeStep halfMu Ns T = T := by
  rw [samplesPerPeriod_def, timeStep_def]
  have hdiv : ((Ns - 1) / (2 * halfMu + 1) : ℕ) * (2 * halfMu + 1) = Ns - 1 :=
    Nat.div_mul_cancel hdvd
  have hcast : (((Ns - 1) / (2 * halfMu + 1) : ℕ) : ℝ) * ((2 * halfMu + 1 : ℕ) : ℝ) =
      ((Ns - 1 : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have hden : ((Ns - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (((Ns - 1) / (2 * halfMu + 1) : ℕ) : ℝ) *
        (((2 * halfMu + 1 : ℕ) : ℝ) * T / ((Ns - 1 : ℕ) : ℝ))
        = ((((Ns - 1) / (2 * halfMu + 1) : ℕ) : ℝ) * ((2 * halfMu + 1 : ℕ) : ℝ)) * T /
          ((Ns - 1 : ℕ) : ℝ) := by ring
    _ = ((Ns - 1 : ℕ) : ℝ) * T / ((Ns - 1 : ℕ) : ℝ) := by rw [hcast]
    _ = T := mul_div_cancel_left₀ T hden

/-- Zero-padding duration equivalence:
`1 / ((2 * halfMu + 1) * T + Tzp) = Δα / (2 * T) ↔ Tzp = (2 / Δα - (2 * halfMu + 1)) * T`. -/
theorem zeroPaddingDuration_iff {halfMu : ℕ} {T Δα Tzp : ℝ} (hT : 0 < T) (hΔ : 0 < Δα)
    (hPos : 0 < ((2 * halfMu + 1 : ℕ) : ℝ) * T + Tzp) :
    1 / (((2 * halfMu + 1 : ℕ) : ℝ) * T + Tzp) = Δα / (2 * T) ↔
      Tzp = (2 / Δα - ((2 * halfMu + 1 : ℕ) : ℝ)) * T := by
  rw [div_eq_div_iff hPos.ne' (by positivity : 2 * T ≠ 0), one_mul]
  constructor
  · intro hEq
    have hmul : Δα * (((2 * halfMu + 1 : ℕ) : ℝ) * T + Tzp) = 2 * T := hEq.symm
    have hsum : ((2 * halfMu + 1 : ℕ) : ℝ) * T + Tzp = (2 / Δα) * T := by
      field_simp [hΔ.ne']
      linarith
    linarith
  · intro hTzp
    rw [hTzp]
    field_simp [hΔ.ne']
    ring

end Discretization

/-! ### Discrete Received Signal, Problem (P4), Zero-Padding, and Cyclic Plancherel -/

section DiscreteP4

/-- Discretized received baseband signal at time index `m : ℤ` with discrete period shift
`samplesPerPeriod : ℤ` and ISI half-width `halfMu`. -/
def discreteReceivedSignal {K N : ℕ} (halfMu : ℕ) (samplesPerPeriod : ℤ) (a : ℝ)
    (z : Fin K → ZMod N → ℝ) (b h : Fin K → ℝ) (x : Fin K → ℤ → ℝ)
    (m : ℤ) (n : ℝ) : ℝ :=
  a * ((∑ k : Fin K, x k 0 * z k (m : ZMod N) * b k * h k) + n) +
    a * (∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K,
      x k q * z k ((m + q * samplesPerPeriod : ℤ) : ZMod N) * b k * h k)

/-- Definitional unfolding of `discreteReceivedSignal`. -/
theorem discreteReceivedSignal_def {K N : ℕ} (halfMu : ℕ) (samplesPerPeriod : ℤ) (a : ℝ)
    (z : Fin K → ZMod N → ℝ) (b h : Fin K → ℝ) (x : Fin K → ℤ → ℝ)
    (m : ℤ) (n : ℝ) :
    discreteReceivedSignal halfMu samplesPerPeriod a z b h x m n =
      a * ((∑ k : Fin K, x k 0 * z k (m : ZMod N) * b k * h k) + n) +
        a * (∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K,
          x k q * z k ((m + q * samplesPerPeriod : ℤ) : ZMod N) * b k * h k) := by
  unfold discreteReceivedSignal
  rfl

/-- Exact bridge showing that `discreteReceivedSignal` at integer sample `m` coincides with
`receivedSignalISI` evaluated at normalized synchronization offset `(m : ℝ) / samplesPerPeriod`
whenever the discrete waveforms sample continuous waveforms `zCont` on the grid `j * Δt` with
`T = samplesPerPeriod * Δt`. -/
theorem discreteReceivedSignal_eq_receivedSignalISI {K N : ℕ} (halfMu : ℕ)
    {samplesPerPeriod : ℤ} (hspp : samplesPerPeriod ≠ 0) (Δt a : ℝ)
    (z : Fin K → ZMod N → ℝ) (zCont : Fin K → ℝ → ℝ) (b h : Fin K → ℝ)
    (x : Fin K → ℤ → ℝ) (m : ℤ) (n : ℝ)
    (hz : ∀ k : Fin K, ∀ q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ),
      z k ((m + q * samplesPerPeriod : ℤ) : ZMod N) =
        zCont k (((m + q * samplesPerPeriod : ℤ) : ℝ) * Δt)) :
    discreteReceivedSignal halfMu samplesPerPeriod a z b h x m n =
      receivedSignalISI halfMu ((samplesPerPeriod : ℝ) * Δt) a zCont b h x
        (fun _ ↦ (m : ℝ) / (samplesPerPeriod : ℝ)) n := by
  have hsppR : (samplesPerPeriod : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hspp
  rw [discreteReceivedSignal_def, receivedSignalISI_def]
  have h0 : ∀ k : Fin K,
      z k (m : ZMod N) = zCont k (((m : ℝ) / (samplesPerPeriod : ℝ)) *
        ((samplesPerPeriod : ℝ) * Δt)) := by
    intro k
    have hz0 := hz k 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simp only [zero_mul, add_zero] at hz0 ⊢
    rw [hz0]
    congr 1
    field_simp
  have hISI : ∀ q ∈ isiIndexSet halfMu, ∀ k : Fin K,
      z k ((m + q * samplesPerPeriod : ℤ) : ZMod N) =
        zCont k (((samplesPerPeriod : ℝ) * Δt) *
          ((q : ℝ) + (m : ℝ) / (samplesPerPeriod : ℝ))) := by
    intro q hq k
    have hqIcc : q ∈ Finset.Icc (-(halfMu : ℤ)) (halfMu : ℤ) := by
      rw [mem_isiIndexSet] at hq
      exact Finset.mem_Icc.mpr ⟨hq.1, hq.2.1⟩
    rw [hz k q hqIcc]
    congr 1
    push_cast
    field_simp
    ring
  congr 1
  · congr 1
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h0 k]
  · congr 1
    refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hISI q hq k]

/-- Zero-padding a real length-`Ns` vector `z : ZMod Ns → ℝ` by `Nzp` zeros to a complex
vector of length `Ns + Nzp` on `ZMod (Ns + Nzp)`. -/
def zeroPadWaveform (Ns Nzp : ℕ) (z : ZMod Ns → ℝ) :
    ZMod (Ns + Nzp) → ℂ :=
  fun j ↦ if j.val < Ns then (z (j.val : ZMod Ns) : ℂ) else 0

/-- Definitional unfolding of `zeroPadWaveform`. -/
theorem zeroPadWaveform_def (Ns Nzp : ℕ) (z : ZMod Ns → ℝ) :
    zeroPadWaveform Ns Nzp z =
      fun j : ZMod (Ns + Nzp) ↦ if j.val < Ns then (z (j.val : ZMod Ns) : ℂ) else 0 := by
  unfold zeroPadWaveform
  rfl

/-- Pointwise evaluation formula for `zeroPadWaveform`. -/
theorem zeroPadWaveform_apply (Ns Nzp : ℕ) (z : ZMod Ns → ℝ)
    (j : ZMod (Ns + Nzp)) :
    zeroPadWaveform Ns Nzp z j = if j.val < Ns then (z (j.val : ZMod Ns) : ℂ) else 0 := by
  unfold zeroPadWaveform
  rfl

/-- Zero-padding with `0` extra samples leaves the complexified waveform unchanged. -/
@[simp]
theorem zeroPadWaveform_zero (Ns : ℕ) [NeZero Ns] (z : ZMod Ns → ℝ) (j : ZMod Ns) :
    zeroPadWaveform Ns 0 z j = (z j : ℂ) := by
  simp only [zeroPadWaveform_apply, j.val_lt, ↓reduceIte, ZMod.natCast_zmod_val]

/-- Cyclic Parseval energy of a zero-padded waveform on `ZMod (Ns + Nzp)` in terms of the original
length-`Ns` waveform. -/
theorem sum_norm_zeroPadWaveform_sq (Ns Nzp : ℕ) [NeZero Ns] [NeZero (Ns + Nzp)]
    (z : ZMod Ns → ℝ) :
    ∑ k : ZMod (Ns + Nzp), ‖ZMod.dft (zeroPadWaveform Ns Nzp z) k‖ ^ 2 =
      ((Ns + Nzp : ℕ) : ℝ) * ∑ j : ZMod Ns, (z j) ^ 2 := by
  rw [ZMod.sum_norm_dft_sq_eq]
  congr 1
  have h1 : (∑ j : ZMod (Ns + Nzp), ‖zeroPadWaveform Ns Nzp z j‖ ^ 2) =
      ∑ j : ZMod (Ns + Nzp), if j.val < Ns then (z (j.val : ZMod Ns)) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zeroPadWaveform_apply]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (j : ZMod (Ns + Nzp)) _ ↦ (j.val : ZMod Ns)) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_univ _
  · intro j₁ hj₁ j₂ hj₂ hEq
    have h1lt : j₁.val < Ns := (Finset.mem_filter.mp hj₁).2
    have h2lt : j₂.val < Ns := (Finset.mem_filter.mp hj₂).2
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hval
    exact ZMod.val_injective (Ns + Nzp) hval
  · intro x _
    have hxlt : x.val < Ns + Nzp := Nat.lt_of_lt_of_le x.val_lt (Nat.le_add_right Ns Nzp)
    refine ⟨(x.val : ZMod (Ns + Nzp)), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hxlt]
      exact x.val_lt
    · rw [ZMod.val_natCast_of_lt hxlt, ZMod.natCast_zmod_val]
  · intro j _; rfl

/-- Feasibility predicate for the discrete waveform design problem `(P4)` on `ZMod N`:
1. `∑ n : ZMod N, ‖ZMod.dft z n‖ = E` (`C₁`);
2. `ZMod.dft z (n : ZMod N) = 0` for all `Nt < n < N` (`C₂`);
3. `z (m : ZMod N) = z (-(m : ZMod N))` for all `0 < m ≤ halfNs` (`C₃`). -/
def IsFeasibleP4 (N Nt halfNs : ℕ) [NeZero N] (E : ℝ) (z : ZMod N → ℝ) : Prop :=
  (∑ n : ZMod N, ‖ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) n‖ = E) ∧
    (∀ n : ℕ, Nt < n → n < N → ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) (n : ZMod N) = 0) ∧
    (∀ m : ℕ, 0 < m → m ≤ halfNs → z (m : ZMod N) = z (-(m : ZMod N)))

/-- Unfolding characterization for `IsFeasibleP4`. -/
theorem isFeasibleP4_def (N Nt halfNs : ℕ) [NeZero N] (E : ℝ) (z : ZMod N → ℝ) :
    IsFeasibleP4 N Nt halfNs E z ↔
      (∑ n : ZMod N, ‖ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) n‖ = E) ∧
      (∀ n : ℕ, Nt < n → n < N → ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) (n : ZMod N) = 0) ∧
      (∀ m : ℕ, 0 < m → m ≤ halfNs → z (m : ZMod N) = z (-(m : ZMod N))) := by rfl

/-- Any `(P4)`-feasible target spectral sum `E` is nonnegative. -/
theorem IsFeasibleP4.energy_nonneg {N Nt halfNs : ℕ} [NeZero N] {E : ℝ} {z : ZMod N → ℝ}
    (hz : IsFeasibleP4 N Nt halfNs E z) : 0 ≤ E := by
  rw [← hz.1]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Whenever `N ≤ 2 * halfNs + 1`, the `(P4)` symmetry constraint `C₃` implies global even
symmetry `z (-j) = z j` on `ZMod N`. -/
theorem IsFeasibleP4.even_on_zmod {N Nt halfNs : ℕ} [NeZero N] {E : ℝ} {z : ZMod N → ℝ}
    (hN : N ≤ 2 * halfNs + 1) (hz : IsFeasibleP4 N Nt halfNs E z) (j : ZMod N) :
    z (-j) = z j := by
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := by rw [← ZMod.natCast_zmod_val j, hj0, Nat.cast_zero]
    simp [hj]
  · by_cases hjle : j.val ≤ halfNs
    · have h := hz.2.2 j.val (Nat.pos_of_ne_zero hj0) hjle
      rw [ZMod.natCast_zmod_val] at h
      exact h.symm
    · let m : ℕ := N - j.val
      have hm_pos : 0 < m := Nat.sub_pos_of_lt j.val_lt
      have hm_le : m ≤ halfNs := by omega
      have hm_eq : (m : ZMod N) = -j := by
        dsimp only [m]
        rw [Nat.cast_sub j.val_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      have hsym := hz.2.2 m hm_pos hm_le
      rwa [hm_eq, neg_neg] at hsym

/-- Non-vacuity witness for `(P4)`: for any `N > 0`, `Nt`, `halfNs`, and `0 ≤ E`, the constant
waveform `j ↦ E / N` is `(P4)`-feasible. -/
theorem exists_feasibleP4_witness (N Nt halfNs : ℕ) [NeZero N] {E : ℝ} (hE : 0 ≤ E) :
    ∃ z : ZMod N → ℝ, IsFeasibleP4 N Nt halfNs E z := by
  let z : ZMod N → ℝ := fun _ ↦ E / (N : ℝ)
  have hdft : ∀ k : ZMod N,
      ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) k = if k = 0 then (E : ℂ) else 0 := by
    have hconst1 : (fun _ : ZMod N ↦ (1 : ℂ)) = ZMod.dft (Pi.single 0 (1 : ℂ)) := by
      ext k
      rw [ZMod.dft_delta, zero_mul, neg_zero, AddChar.map_zero_eq_one]
    have hdft1 : ∀ k : ZMod N, ZMod.dft (fun _ : ZMod N ↦ (1 : ℂ)) k =
        if k = 0 then (N : ℂ) else 0 := by
      intro k
      have hk := congrFun (congrArg ZMod.dft hconst1) k
      rw [ZMod.dft_dft] at hk
      simp only [smul_eq_mul, Pi.single_apply, neg_eq_zero, mul_ite, mul_one, mul_zero] at hk
      rw [← hk]
    intro k
    have hmul : (fun j : ZMod N ↦ (z j : ℂ)) = fun j ↦ ((E / (N : ℝ) : ℝ) : ℂ) * (1 : ℂ) := by
      ext j
      simp [z]
    rw [hmul, ZMod.dft_const_mul]
    dsimp only
    rw [hdft1 k]
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    split_ifs with hk
    · push_cast
      field_simp
    · simp
  refine ⟨z, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · simp_rw [hdft, apply_ite norm, norm_zero, Finset.sum_ite_eq']
    simp [Finset.mem_univ, Complex.norm_real, Real.norm_of_nonneg hE]
  · intro n hnLt hnN
    rw [hdft]
    have hne : (n : ZMod N) ≠ 0 := by
      intro h0
      have hdvd : N ∣ n := (ZMod.natCast_eq_zero_iff n N).mp h0
      have hle : N ≤ n := Nat.le_of_dvd (by omega) hdvd
      omega
    simp [hne]

/-- **Discrete Plancherel Energy Identity**: for any real signal `z : ZMod N → ℝ`,
`∑ n, ‖ZMod.dft z n‖ ^ 2 = N * ∑ j, (z j) ^ 2`. -/
theorem discrete_plancherel_energy {N : ℕ} [NeZero N] (z : ZMod N → ℝ) :
    ∑ n : ZMod N, ‖ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) n‖ ^ 2 =
      (N : ℝ) * ∑ j : ZMod N, (z j) ^ 2 := by
  simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    ZMod.sum_norm_dft_sq_eq (fun j : ZMod N ↦ (z j : ℂ))

/-- Conjugate symmetry of the DFT of a real-valued signal on `ZMod N`:
`ZMod.dft z (-n) = star (ZMod.dft z n)`. -/
theorem dft_real_neg {N : ℕ} [NeZero N] (z : ZMod N → ℝ) (n : ZMod N) :
    ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) (-n) =
      star (ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) n) := by
  rw [ZMod.dft_apply, ZMod.dft_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [mul_neg, neg_neg, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, neg_neg]

/-- **DFT of a real even signal is even and real-valued**: if `∀ j : ZMod N, z (-j) = z j`,
then `ZMod.dft z` is an even function and has zero imaginary part everywhere. -/
theorem dft_even_of_symmetric {N : ℕ} [NeZero N] {z : ZMod N → ℝ}
    (hz : ∀ j : ZMod N, z (-j) = z j) :
    Function.Even (ZMod.dft (fun j : ZMod N ↦ (z j : ℂ))) ∧
      ∀ n : ZMod N, (ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) n).im = 0 := by
  have heven : Function.Even (ZMod.dft (fun j : ZMod N ↦ (z j : ℂ))) :=
    ZMod.dft_even_iff.mpr fun j ↦ by simp [hz j]
  refine ⟨heven, fun n ↦ ?_⟩
  have hconj : star (ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) n) =
      ZMod.dft (fun j : ZMod N ↦ (z j : ℂ)) n :=
    (dft_real_neg z n).symm.trans (heven n)
  exact Complex.conj_eq_iff_im.mp hconj

/-- Non-constant `(P4)` feasibility witness on `ZMod 4` (`N = 4`, cutoff `Nt = 2`, `halfNs = 2`,
`E = 8`): there exists a symmetric real signal `z : ZMod 4 → ℝ` with two active passband DFT
harmonics (`k = 0, 2`), vanishing stopband (`2 < n < 4`), and non-constant time samples
(`∃ j, z j ≠ z 0`). -/
theorem exists_nonconstant_feasibleP4_witness :
    ∃ z : ZMod 4 → ℝ, IsFeasibleP4 4 2 2 8 z ∧ ∃ j : ZMod 4, z j ≠ z 0 := by
  let gNat : ZMod 4 → ℕ := fun k ↦ if k = 0 ∨ k = 2 then 1 else 0
  have hgNatSym : ∀ k : ZMod 4, gNat (-k) = gNat k := by decide
  let g : ZMod 4 → ℝ := fun k ↦ (gNat k : ℝ)
  have hgSym : ∀ k : ZMod 4, g (-k) = g k := fun k ↦ by simp [g, hgNatSym k]
  have hsumR : ∀ f : ZMod 4 → ℝ, (∑ x : ZMod 4, f x) = f 0 + f 1 + f 2 + f 3 :=
    fun f ↦ Fin.sum_univ_four f
  have hsumC : ∀ f : ZMod 4 → ℂ, (∑ x : ZMod 4, f x) = f 0 + f 1 + f 2 + f 3 :=
    fun f ↦ Fin.sum_univ_four f
  obtain ⟨hEvenW, hImW⟩ := dft_even_of_symmetric hgSym
  let z : ZMod 4 → ℝ := fun j ↦ (ZMod.dft (fun k : ZMod 4 ↦ (g k : ℂ)) j).re
  have hzC : (fun j : ZMod 4 ↦ (z j : ℂ)) = ZMod.dft (fun k : ZMod 4 ↦ (g k : ℂ)) :=
    funext fun j ↦ Complex.ext rfl (hImW j).symm
  have hdftZ : ∀ n : ZMod 4,
      ZMod.dft (fun j : ZMod 4 ↦ (z j : ℂ)) n = (4 : ℂ) * (g n : ℂ) := fun n ↦ by
    rw [hzC, ZMod.dft_dft]
    simp [smul_eq_mul, hgSym n]
  have hg0 : g 0 = 1 := by simp [g, gNat]
  have hg1 : g 1 = 0 := by
    have h1 : gNat 1 = 0 := by decide
    simp [g, h1]
  have hg2 : g 2 = 1 := by simp [g, gNat]
  have hg3 : g 3 = 0 := by
    have h3 : gNat 3 = 0 := by decide
    simp [g, h3]
  refine ⟨z, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp_rw [hdftZ]
    rw [hsumR, hg0, hg1, hg2, hg3]
    norm_num
  · intro n hn2 hn4
    have hn3 : n = 3 := by omega
    subst hn3
    rw [hdftZ]
    have hcast : ((3 : ℕ) : ZMod 4) = 3 := rfl
    rw [hcast, hg3]
    simp
  · intro m _ _
    dsimp only [z]
    exact congrArg Complex.re (hEvenW (m : ZMod 4)).symm
  · by_contra! hConst
    have hz0 : z 0 = 2 := by
      dsimp only [z]
      rw [ZMod.dft_apply, hsumC, hg0, hg1, hg2, hg3]
      simp; norm_num
    have hPlanch := discrete_plancherel_energy z
    simp_rw [hdftZ, hConst, hz0] at hPlanch
    rw [hsumR, hsumR, hg0, hg1, hg2, hg3] at hPlanch
    norm_num at hPlanch

end DiscreteP4

/-! ### Remark 1: Discrete Synchronization PMF Reduction -/

section RemarkOne

/-- Cardinality `M = (Ns - 1) / (2 * halfMu + 1) + 1` of the discrete synchronization grid
spanning `[-T / 2, T / 2]`. -/
def syncGridCard (halfMu Ns : ℕ) : ℕ :=
  (Ns - 1) / (2 * halfMu + 1) + 1

/-- Definitional unfolding of `syncGridCard`. -/
theorem syncGridCard_def (halfMu Ns : ℕ) :
    syncGridCard halfMu Ns = (Ns - 1) / (2 * halfMu + 1) + 1 := by
  unfold syncGridCard
  rfl

/-- Concrete finite synchronization grid of cardinality `syncGridCard halfMu Ns`. -/
abbrev SyncGrid (halfMu Ns : ℕ) : Type :=
  Fin (syncGridCard halfMu Ns)

/-- Cardinality of `SyncGrid halfMu Ns`. -/
theorem card_syncGrid (halfMu Ns : ℕ) :
    Fintype.card (SyncGrid halfMu Ns) = (Ns - 1) / (2 * halfMu + 1) + 1 :=
  Fintype.card_fin _

/-- Expected discrete conditional ISI MSE under independent identical per-transmitter
synchronization PMFs `fEps` on a finite synchronization grid `S`. -/
def discreteMultiTransmitterMSE {S : Type*} [Fintype S] {K : ℕ} (halfMu : ℕ)
    (T a σSq : ℝ) (z : Fin K → ℝ → ℝ) (b h : Fin K → ℝ)
    (offset : S → ℝ) (fEps : S → ℝ) : ℝ :=
  ∑ v : Fin K → S, (∏ k : Fin K, fEps (v k)) *
    condMSEISI halfMu T a σSq z b h (fun k ↦ offset (v k))

/-- Definitional unfolding of `discreteMultiTransmitterMSE`. -/
theorem discreteMultiTransmitterMSE_def {S : Type*} [Fintype S] {K : ℕ} (halfMu : ℕ)
    (T a σSq : ℝ) (z : Fin K → ℝ → ℝ) (b h : Fin K → ℝ)
    (offset : S → ℝ) (fEps : S → ℝ) :
    discreteMultiTransmitterMSE halfMu T a σSq z b h offset fEps =
      ∑ v : Fin K → S, (∏ k : Fin K, fEps (v k)) *
        condMSEISI halfMu T a σSq z b h (fun k ↦ offset (v k)) := by
  unfold discreteMultiTransmitterMSE
  rfl

/-- Expected discrete conditional ISI MSE under a single common receiver synchronization PMF
`fEps` on a finite synchronization grid `S`. -/
def discreteSingleReceiverMSE {S : Type*} [Fintype S] {K : ℕ} (halfMu : ℕ)
    (T a σSq : ℝ) (z : Fin K → ℝ → ℝ) (b h : Fin K → ℝ)
    (offset : S → ℝ) (fEps : S → ℝ) : ℝ :=
  ∑ m : S, fEps m * condMSEISI halfMu T a σSq z b h (fun _ ↦ offset m)

/-- Definitional unfolding of `discreteSingleReceiverMSE`. -/
theorem discreteSingleReceiverMSE_def {S : Type*} [Fintype S] {K : ℕ} (halfMu : ℕ)
    (T a σSq : ℝ) (z : Fin K → ℝ → ℝ) (b h : Fin K → ℝ)
    (offset : S → ℝ) (fEps : S → ℝ) :
    discreteSingleReceiverMSE halfMu T a σSq z b h offset fEps =
      ∑ m : S, fEps m * condMSEISI halfMu T a σSq z b h (fun _ ↦ offset m) := by
  unfold discreteSingleReceiverMSE
  rfl

private lemma sum_pi_prod_mul_apply {S : Type*} [Fintype S] {K : ℕ}
    (fEps : S → ℝ) (hSum : ∑ m : S, fEps m = 1) (k : Fin K) (G : S → ℝ) :
    (∑ v : Fin K → S, (∏ j : Fin K, fEps (v j)) * G (v k)) = ∑ m : S, fEps m * G m := by
  let F : Fin K → S → ℝ := fun j m ↦ if j = k then fEps m * G m else fEps m
  have hLHS : (∑ v : Fin K → S, (∏ j : Fin K, fEps (v j)) * G (v k)) =
      ∑ v : Fin K → S, ∏ j : Fin K, F j (v j) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hsplit : (∏ j : Fin K, F j (v j)) =
        F k (v k) * ∏ j ∈ Finset.univ.erase k, F j (v j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ F j (v j)) (Finset.mem_univ k)).symm
    have herase : (∏ j ∈ Finset.univ.erase k, F j (v j)) =
        ∏ j ∈ Finset.univ.erase k, fEps (v j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [F, hne]
    have hFk : F k (v k) = fEps (v k) * G (v k) := by simp [F]
    rw [hsplit, herase, hFk]
    have hprod : (∏ j : Fin K, fEps (v j)) =
        fEps (v k) * ∏ j ∈ Finset.univ.erase k, fEps (v j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ fEps (v j)) (Finset.mem_univ k)).symm
    rw [hprod]
    ring
  rw [hLHS, ← Fintype.prod_sum F]
  have hfac : ∀ j : Fin K, (∑ m : S, F j m) =
      if j = k then ∑ m : S, fEps m * G m else 1 := by
    intro j
    by_cases hj : j = k
    · subst hj
      simp [F]
    · simp [F, hj, hSum]
  simp_rw [hfac]
  simp [Finset.prod_ite_eq']

/-- **Discrete PMF Equivalence**: for any discrete probability mass function `fEps` on `S` with
`∑ m, fEps m = 1`, replacing the product PMF of independent per-transmitter synchronization offsets
by a single receiver synchronization offset PMF yields the exact same expected ISI MSE. -/
theorem discreteSingleReceiverMSE_eq_discreteMultiTransmitterMSE {S : Type*} [Fintype S] {K : ℕ}
    (halfMu : ℕ) (T a σSq : ℝ) (z : Fin K → ℝ → ℝ) (b h : Fin K → ℝ)
    (offset : S → ℝ) (fEps : S → ℝ) (hSum : ∑ m : S, fEps m = 1) :
    discreteSingleReceiverMSE halfMu T a σSq z b h offset fEps =
      discreteMultiTransmitterMSE halfMu T a σSq z b h offset fEps := by
  classical
  rw [discreteSingleReceiverMSE_def, discreteMultiTransmitterMSE_def]
  let g₀ : Fin K → S → ℝ := fun k m ↦ (a * z k (offset m * T) * b k * h k - 1) ^ 2
  let gISI : ℤ → Fin K → S → ℝ :=
    fun q k m ↦ (a * z k (T * ((q : ℝ) + offset m)) * b k * h k) ^ 2
  have hSingle :
      (∑ m : S, fEps m * condMSEISI halfMu T a σSq z b h (fun _ ↦ offset m)) =
        (∑ k : Fin K, ∑ m : S, fEps m * g₀ k m) + σSq * a ^ 2 +
          ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, ∑ m : S, fEps m * gISI q k m := by
    have hterm : ∀ m : S,
        fEps m * condMSEISI halfMu T a σSq z b h (fun _ ↦ offset m) =
          (∑ k : Fin K, fEps m * g₀ k m) + fEps m * (σSq * a ^ 2) +
            ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, fEps m * gISI q k m := by
      intro m
      have hq : fEps m * ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, gISI q k m =
          ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, fEps m * gISI q k m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.mul_sum ..
      rw [condMSEISI_def, mul_add, mul_add, Finset.mul_sum, hq]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hSum, one_mul]
    congr 1
    · congr 1
      exact Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
  have hProdSum : (∑ v : Fin K → S, ∏ k : Fin K, fEps (v k)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin K) (m : S) ↦ fEps m)]
    simp [hSum]
  have hMulti :
      (∑ v : Fin K → S, (∏ k : Fin K, fEps (v k)) *
        condMSEISI halfMu T a σSq z b h (fun k ↦ offset (v k))) =
        (∑ k : Fin K, ∑ m : S, fEps m * g₀ k m) + σSq * a ^ 2 +
          ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, ∑ m : S, fEps m * gISI q k m := by
    have hterm : ∀ v : Fin K → S,
        (∏ k : Fin K, fEps (v k)) *
          condMSEISI halfMu T a σSq z b h (fun k ↦ offset (v k)) =
          (∑ k : Fin K, (∏ j : Fin K, fEps (v j)) * g₀ k (v k)) +
            (∏ k : Fin K, fEps (v k)) * (σSq * a ^ 2) +
            ∑ q ∈ isiIndexSet halfMu,
              ∑ k : Fin K, (∏ j : Fin K, fEps (v j)) * gISI q k (v k) := by
      intro v
      have hq : (∏ j : Fin K, fEps (v j)) *
            ∑ q ∈ isiIndexSet halfMu, ∑ k : Fin K, gISI q k (v k) =
          ∑ q ∈ isiIndexSet halfMu,
            ∑ k : Fin K, (∏ j : Fin K, fEps (v j)) * gISI q k (v k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.mul_sum ..
      rw [condMSEISI_def, mul_add, mul_add, Finset.mul_sum, hq]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hProdSum, one_mul]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact sum_pi_prod_mul_apply fEps hSum k (g₀ k)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact sum_pi_prod_mul_apply fEps hSum k (gISI q k)
  exact hSingle.trans hMulti.symm

/-- Combinatorial complexity reduction: when `1 ≤ K`, the cardinality `M` of a finite
synchronization grid `S` is at most the `M ^ K` combinations of `Fin K → S`. -/
theorem card_syncGrid_le_card_pi (S : Type*) [Fintype S] {K : ℕ} (hK : 1 ≤ K) :
    Fintype.card S ≤ Fintype.card (Fin K → S) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.le_self_pow (by omega) (Fintype.card S)

/-- Strict complexity reduction `M < M ^ K` whenever `2 ≤ K` and `2 ≤ Fintype.card S`. -/
theorem card_syncGrid_lt_card_pi (S : Type*) [Fintype S] {K : ℕ} (hK : 2 ≤ K)
    (hS : 2 ≤ Fintype.card S) :
    Fintype.card S < Fintype.card (Fin K → S) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  calc
    Fintype.card S < Fintype.card S * Fintype.card S := by nlinarith
    _ = Fintype.card S ^ 2 := (sq (Fintype.card S)).symm
    _ ≤ Fintype.card S ^ K := Nat.pow_le_pow_right (by omega) hK

end RemarkOne

end Papers.arxiv_2405_20877
