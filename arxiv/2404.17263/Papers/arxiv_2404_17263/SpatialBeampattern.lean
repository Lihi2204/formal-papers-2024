module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v2), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17263.PerAPPowerConstraints

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Spatial Transmit Beampattern Gain and Communication Distortion

Operational spatial transmit beampattern definitions (`Eq. (20)` and `Eq. (22)`), orthogonal split
`P^{ave} = P^{ave}_{Com} + P^{ave}_{Sen}`, zero-mean property of PZF precoding vectors, closed-form
communication distortion `P^{ave}_{Com}` (`Eq. (24)` via Lemma 1), and angle independence of the
communication distortion pattern under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2404_17263.pAvePattern`, `Papers.arxiv_2404_17263.pAveComPattern`,
  `Papers.arxiv_2404_17263.pAveSenPattern`, `Papers.arxiv_2404_17263.pAveSenDSPattern`,
  `Papers.arxiv_2404_17263.pAveSenDSTPattern`, `Papers.arxiv_2404_17263.masrOperational`:
  operational spatial beampattern power definitions and MASR.
- `Papers.arxiv_2404_17263.pAvePattern_eq_add`: orthogonal split `Eq. (20)`.
- `Papers.arxiv_2404_17263.integral_zfPrecoder_eq_zero`: zero-mean PZF precoding vector.
- `Papers.arxiv_2404_17263.pAveComPattern_eq_pAveComClosed`,
  `Papers.arxiv_2404_17263.pAveComPattern_angle_independent`: `Eq. (24)` and angle independence.

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v2`):
  - Section II-D (`L736–830`).
-/

public section

namespace Papers.arxiv_2404_17263

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator

/-! ### Spatial Beampattern Definitions and Orthogonal Split (`eq:pavet1`, `L744–770`) -/

private lemma dotProduct_finset_sum_right {N : ℕ} {α : Type*} (u : Fin N → ℂ) (s : Finset α)
    (f : α → Fin N → ℂ) : u ⬝ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, u ⬝ᵥ f i := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

/-- Transmit spatial beampattern gain `P^{ave}(θ_{t,m∈M})` (`Eq. (20)`, `eq:pavet1`). -/
noncomputable def pAvePattern {M K L τt : ℕ} (N : ℕ) (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (θVec : Fin M → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) :
    ℝ :=
  ∫ z : DownlinkSignalSpace M K L τt N,
    ‖∑ m : Fin M, star (ulaResponse d lam (θVec m) N) ⬝ᵥ
      txAPVec ρ ρt β Φ S W d lam θ a ηc ηs z.1 z.2.1 z.2.2.1 m‖ ^ 2
    ∂downlinkSignalMeasure M K L τt N μxc μxr

lemma pAvePattern_def {M K L τt : ℕ} (N : ℕ) (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (θVec : Fin M → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) :
    pAvePattern N ρ ρt β Φ S W d lam θ θVec a ηc ηs μxc μxr =
      ∫ z : DownlinkSignalSpace M K L τt N,
        ‖∑ m : Fin M, star (ulaResponse d lam (θVec m) N) ⬝ᵥ
          txAPVec ρ ρt β Φ S W d lam θ a ηc ηs z.1 z.2.1 z.2.2.1 m‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr := (rfl)

/-- Communication spatial beampattern distortion `P^{ave}_{Com}(θ_{t,m∈M})` (`Eq. (20)`). -/
noncomputable def pAveComPattern {M K L τt : ℕ} (N : ℕ) (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θVec : Fin M → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) : ℝ :=
  ∫ z : DownlinkSignalSpace M K L τt N,
    ‖∑ m : Fin M, (Real.sqrt (a m) : ℂ) *
      (star (ulaResponse d lam (θVec m) N) ⬝ᵥ txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m)‖ ^ 2
    ∂downlinkSignalMeasure M K L τt N μxc μxr

lemma pAveComPattern_def {M K L τt : ℕ} (N : ℕ) (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θVec : Fin M → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) :
    pAveComPattern N ρ ρt β Φ S W d lam θVec a ηc μxc μxr =
      ∫ z : DownlinkSignalSpace M K L τt N,
        ‖∑ m : Fin M, (Real.sqrt (a m) : ℂ) *
          (star (ulaResponse d lam (θVec m) N) ⬝ᵥ txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m)‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr := (rfl)

/-- Sensing spatial beampattern power `P^{ave}_{Sen}(θ_{t,m∈M})` (`Eq. (20)`). -/
noncomputable def pAveSenPattern {M K L : ℕ} (τt N : ℕ) (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (θVec : Fin M → ℝ) (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) : ℝ :=
  ∫ z : DownlinkSignalSpace M K L τt N,
    ‖∑ m : Fin M, (Real.sqrt (1 - a m) : ℂ) *
      (star (ulaResponse d lam (θVec m) N) ⬝ᵥ txSenVec ρ d lam θ ηs z.2.2.1 m)‖ ^ 2
    ∂downlinkSignalMeasure M K L τt N μxc μxr

lemma pAveSenPattern_def {M K L : ℕ} (τt N : ℕ) (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (θVec : Fin M → ℝ) (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) :
    pAveSenPattern τt N ρ d lam θ θVec a ηs μxc μxr =
      ∫ z : DownlinkSignalSpace M K L τt N,
        ‖∑ m : Fin M, (Real.sqrt (1 - a m) : ℂ) *
          (star (ulaResponse d lam (θVec m) N) ⬝ᵥ txSenVec ρ d lam θ ηs z.2.2.1 m)‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr := (rfl)

/-- Desired `l`-th target sensing component of `txSenVec` (`L776–785`). -/
noncomputable def txSenTargetVec {M L N : ℕ} (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (ηs : Fin M → Fin L → ℝ) (xr : Fin M → Fin L → ℂ) (m : Fin M) (l : Fin L) : Fin N → ℂ :=
  (Real.sqrt (ρ * ηs m l) : ℂ) • (xr m l • ulaResponse d lam (θ m l) N)

lemma txSenTargetVec_def {M L N : ℕ} (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (ηs : Fin M → Fin L → ℝ) (xr : Fin M → Fin L → ℂ) (m : Fin M) (l : Fin L) :
    txSenTargetVec (N := N) ρ d lam θ ηs xr m l =
      (Real.sqrt (ρ * ηs m l) : ℂ) • (xr m l • ulaResponse d lam (θ m l) N) := (rfl)

/-- Sidelobe distortion component of `txSenVec` with respect to target `l` (`l' ≠ l`). -/
noncomputable def txSenDistortionVec {M L N : ℕ} (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (ηs : Fin M → Fin L → ℝ) (xr : Fin M → Fin L → ℂ) (m : Fin M) (l : Fin L) : Fin N → ℂ :=
  ∑ l' ∈ Finset.univ.erase l,
    (Real.sqrt (ρ * ηs m l') : ℂ) • (xr m l' • ulaResponse d lam (θ m l') N)

lemma txSenDistortionVec_def {M L N : ℕ} (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (ηs : Fin M → Fin L → ℝ) (xr : Fin M → Fin L → ℂ) (m : Fin M) (l : Fin L) :
    txSenDistortionVec (N := N) ρ d lam θ ηs xr m l =
      ∑ l' ∈ Finset.univ.erase l,
        (Real.sqrt (ρ * ηs m l') : ℂ) • (xr m l' • ulaResponse d lam (θ m l') N) := (rfl)

/-- Decomposition `x_{r,m} = t_{ml}^{Sen} + ∑_{l' ≠ l} t_{ml'}^{Sen}` into target `l` and
sidelobe terms. -/
theorem txSenVec_eq_target_add_distortion {M L N : ℕ} (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (ηs : Fin M → Fin L → ℝ) (xr : Fin M → Fin L → ℂ) (m : Fin M) (l : Fin L) :
    txSenVec (N := N) ρ d lam θ ηs xr m =
      txSenTargetVec ρ d lam θ ηs xr m l + txSenDistortionVec ρ d lam θ ηs xr m l := by
  rw [txSenVec_def, txSenTargetVec_def, txSenDistortionVec_def]
  exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)).symm

/-- Operational desired sensing pattern `P^{ave}_{Sen,DS}(θ_{t,ml})` (`Eq. (21)`, `L780–785`). -/
noncomputable def pAveSenDSPattern {M K L : ℕ} (τt N : ℕ) (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) (l : Fin L) : ℝ :=
  ∫ z : DownlinkSignalSpace M K L τt N,
    ‖∑ m : Fin M, (Real.sqrt (1 - a m) : ℂ) *
      (star (ulaResponse d lam (θ m l) N) ⬝ᵥ
        txSenTargetVec ρ d lam θ ηs z.2.2.1 m l)‖ ^ 2
    ∂downlinkSignalMeasure M K L τt N μxc μxr

lemma pAveSenDSPattern_def {M K L : ℕ} (τt N : ℕ) (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) (l : Fin L) :
    pAveSenDSPattern τt N ρ d lam θ a ηs μxc μxr l =
      ∫ z : DownlinkSignalSpace M K L τt N,
        ‖∑ m : Fin M, (Real.sqrt (1 - a m) : ℂ) *
          (star (ulaResponse d lam (θ m l) N) ⬝ᵥ
            txSenTargetVec ρ d lam θ ηs z.2.2.1 m l)‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr := (rfl)

/-- Operational sensing sidelobe distortion pattern `P^{ave}_{Sen,DST}(θ_{t,ml})`
(`Eq. (21)`, `L780–785`). -/
noncomputable def pAveSenDSTPattern {M K L : ℕ} (τt N : ℕ) (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) (l : Fin L) : ℝ :=
  ∫ z : DownlinkSignalSpace M K L τt N,
    ‖∑ m : Fin M, (Real.sqrt (1 - a m) : ℂ) *
      (star (ulaResponse d lam (θ m l) N) ⬝ᵥ
        txSenDistortionVec ρ d lam θ ηs z.2.2.1 m l)‖ ^ 2
    ∂downlinkSignalMeasure M K L τt N μxc μxr

lemma pAveSenDSTPattern_def {M K L : ℕ} (τt N : ℕ) (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) (l : Fin L) :
    pAveSenDSTPattern τt N ρ d lam θ a ηs μxc μxr l =
      ∫ z : DownlinkSignalSpace M K L τt N,
        ‖∑ m : Fin M, (Real.sqrt (1 - a m) : ℂ) *
          (star (ulaResponse d lam (θ m l) N) ⬝ᵥ
            txSenDistortionVec ρ d lam θ ηs z.2.2.1 m l)‖ ^ 2
        ∂downlinkSignalMeasure M K L τt N μxc μxr := (rfl)

/-- Operational Mainlobe-to-Average-Sidelobe Ratio `MASR_l` (`Eq. (22)`, `eq:MASRl`, `L793–795`). -/
noncomputable def masrOperational {M K L τt : ℕ} (N : ℕ) (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) (l : Fin L) : ℝ :=
  pAveSenDSPattern τt N ρ d lam θ a ηs μxc μxr l /
    (pAveComPattern N ρ ρt β Φ S W d lam (fun m ↦ θ m l) a ηc μxc μxr +
      pAveSenDSTPattern τt N ρ d lam θ a ηs μxc μxr l)

lemma masrOperational_def {M K L τt : ℕ} (N : ℕ) (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (S W : Fin M → Finset (Fin K)) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ) (l : Fin L) :
    masrOperational N ρ ρt β Φ S W d lam θ a ηc ηs μxc μxr l =
      pAveSenDSPattern τt N ρ d lam θ a ηs μxc μxr l /
        (pAveComPattern N ρ ρt β Φ S W d lam (fun m ↦ θ m l) a ηc μxc μxr +
          pAveSenDSTPattern τt N ρ d lam θ a ηs μxc μxr l) := (rfl)

/-- Orthogonal split of the transmit spatial beampattern gain (`Eq. (20)`, `eq:pavet1`, `L744–770`):
`P^{ave} = P^{ave}_{Com} + P^{ave}_{Sen}`. -/
theorem pAvePattern_eq_add {M K L τt : ℕ} (N : ℕ) (ρ ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hN : ∀ m, (S m).card < N) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (θVec : Fin M → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hβ : ∀ m k, 0 < β m k)
    (hxc_mem : ∀ k, MemLp (id : ℂ → ℂ) 2 (μxc k))
    (hxr_mem : ∀ m l, MemLp (id : ℂ → ℂ) 2 (μxr m l))
    (hxr_mean : ∀ m l, ∫ w : ℂ, w ∂μxr m l = 0) :
    pAvePattern N ρ ρt β Φ S W d lam θ θVec a ηc ηs μxc μxr =
      pAveComPattern N ρ ρt β Φ S W d lam θVec a ηc μxc μxr +
        pAveSenPattern τt N ρ d lam θ θVec a ηs μxc μxr := by
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  obtain ⟨_, hxr_law⟩ := iIndepFun_xr_downlink M K L τt N μxc μxr
  let C (z : DownlinkSignalSpace M K L τt N) : ℂ := ∑ m : Fin M, (Real.sqrt (a m) : ℂ) *
    (star (ulaResponse d lam (θVec m) N) ⬝ᵥ txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m)
  let R (z : DownlinkSignalSpace M K L τt N) : ℂ := ∑ m : Fin M, (Real.sqrt (1 - a m) : ℂ) *
    (star (ulaResponse d lam (θVec m) N) ⬝ᵥ txSenVec ρ d lam θ ηs z.2.2.1 m)
  have hsum (z : DownlinkSignalSpace M K L τt N) :
      ∑ m : Fin M, star (ulaResponse d lam (θVec m) N) ⬝ᵥ
        txAPVec ρ ρt β Φ S W d lam θ a ηc ηs z.1 z.2.1 z.2.2.1 m = C z + R z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [txAPVec_def, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hC_mem : MemLp C 2 P := memLp_finsetSum Finset.univ fun m _ ↦
    (memLp_txComVec_dot ρ ρt β hΦ hN ηc μxc μxr hτ hρt hβ hxc_mem m
      (star (ulaResponse d lam (θVec m) N))).const_mul _
  have hR_mem : MemLp R 2 P := memLp_finsetSum Finset.univ fun m _ ↦
    (memLp_txSenVec_dot ρ d lam θ ηs μxc μxr hxr_mem m
      (star (ulaResponse d lam (θVec m) N))).const_mul _
  have hmC₀ : Measurable (fun q : UplinkPilotSpace M K τt N × (Fin K → ℂ) ↦ ∑ m : Fin M,
      (Real.sqrt (a m) : ℂ) * (star (ulaResponse d lam (θVec m) N) ⬝ᵥ
        txComVec ρ ρt β Φ S W ηc q.1 q.2 m)) := by
    refine Finset.measurable_sum Finset.univ fun m _ ↦ measurable_const.mul
      (Finset.measurable_sum Finset.univ fun n _ ↦ measurable_const.mul ?_)
    rw [show (fun q : UplinkPilotSpace M K τt N × (Fin K → ℂ) ↦
        txComVec ρ ρt β Φ S W ηc q.1 q.2 m n) = fun q ↦
        ∑ k ∈ S m, (Real.sqrt (ρ * ηc m k) : ℂ) * (q.2 k * zfPrecoder ρt β Φ S q.1 m k n) +
        ∑ k ∈ W m, (Real.sqrt (ρ * ηc m k) : ℂ) * (q.2 k * mrPrecoder ρt β Φ q.1 m k n) from
      funext fun q ↦ by simp [txComVec_def, Finset.sum_apply]]
    exact (Finset.measurable_sum _ fun k _ ↦ (((measurable_pi_apply k).comp measurable_snd).mul
      (((measurable_pi_apply n).comp (measurable_zfPrecoder ρt β Φ S m k)).comp
        measurable_fst)).const_mul _).add (Finset.measurable_sum _ fun k _ ↦
      (((measurable_pi_apply k).comp measurable_snd).mul (((measurable_pi_apply n).comp
        (measurable_mrPrecoder ρt β Φ m k)).comp measurable_fst)).const_mul _)
  have hmR₀ : Measurable (fun xr : Fin M → Fin L → ℂ ↦ ∑ m : Fin M,
      (Real.sqrt (1 - a m) : ℂ) * (star (ulaResponse d lam (θVec m) N) ⬝ᵥ
        txSenVec ρ d lam θ ηs xr m)) := by
    refine Finset.measurable_sum Finset.univ fun m _ ↦ measurable_const.mul ?_
    simp_rw [dotProduct_txSenVec]
    exact Finset.measurable_sum Finset.univ fun l _ ↦ ((measurable_pi_apply l).comp
      (measurable_pi_apply m : Measurable (fun xr : Fin M → Fin L → ℂ ↦ xr m))).const_mul _
  have hCR_ind : C ⟂ᵢ[P] (fun z ↦ star (R z)) :=
    (indepFun_pilotXc_xr_downlink M K L τt N μxc μxr).comp hmC₀
      (continuous_star.measurable.comp hmR₀)
  have hR_mean : ∫ z, R z ∂P = 0 := by
    have hR_eq (z : DownlinkSignalSpace M K L τt N) : R z = ∑ m : Fin M, ∑ l : Fin L,
        ((Real.sqrt (1 - a m) : ℂ) * ((Real.sqrt (ρ * ηs m l) : ℂ) *
          (star (ulaResponse d lam (θVec m) N) ⬝ᵥ ulaResponse d lam (θ m l) N))) *
          z.2.2.1 m l := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dotProduct_txSenVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hint_ml (m : Fin M) (l : Fin L) : Integrable (fun z : DownlinkSignalSpace M K L τt N ↦
        ((Real.sqrt (1 - a m) : ℂ) * ((Real.sqrt (ρ * ηs m l) : ℂ) *
          (star (ulaResponse d lam (θVec m) N) ⬝ᵥ ulaResponse d lam (θ m l) N))) *
          z.2.2.1 m l) P :=
      (((hxr_law m l).memLp_comp (hxr_mem m l)).integrable one_le_two).const_mul _
    simp_rw [hR_eq]
    rw [integral_finsetSum Finset.univ fun m _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint_ml m l]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_ml m l]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [integral_const_mul, show ∫ z : DownlinkSignalSpace M K L τt N, z.2.2.1 m l ∂P = 0 from by
      simpa [Function.comp_def] using ((hxr_law m l).integral_comp
        continuous_id.aestronglyMeasurable).trans (hxr_mean m l), mul_zero]
  have hcross_c : ∫ z, C z * star (R z) ∂P = 0 := by
    have hstar : ∫ z, star (R z) ∂P = 0 := by
      simpa [hR_mean] using
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm (hR_mem.integrable one_le_two)
    rw [hCR_ind.integral_fun_mul_eq_mul_integral hC_mem.aestronglyMeasurable
      hR_mem.star.aestronglyMeasurable, hstar, mul_zero]
  have hcross_re : ∫ z, 2 * (C z * star (R z)).re ∂P = 0 := by
    have hre := Complex.reCLM.integral_comp_comm (hC_mem.integrable_mul hR_mem.star)
    simp only [Complex.reCLM_apply] at hre
    rw [integral_const_mul, show ∫ z, (C z * star (R z)).re ∂P = (∫ z, C z * star (R z) ∂P).re
      from hre, hcross_c, Complex.zero_re, mul_zero]
  have hsplit (z : DownlinkSignalSpace M K L τt N) :
      ‖C z + R z‖ ^ 2 = ‖C z‖ ^ 2 + ‖R z‖ ^ 2 + 2 * (C z * star (R z)).re := by
    have h := congrArg Complex.re (show (C z + R z) * star (C z + R z) =
        C z * star (C z) + R z * star (R z) + (C z * star (R z) + star (C z * star (R z))) by
      simp only [star_add, star_mul, star_star]; ring)
    simp only [Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.conj_re] at h
    rw [Complex.star_def]; linarith
  have hiC : Integrable (fun z ↦ ‖C z‖ ^ 2) P := hC_mem.integrable_norm_pow two_ne_zero
  have hiR : Integrable (fun z ↦ ‖R z‖ ^ 2) P := hR_mem.integrable_norm_pow two_ne_zero
  have hiCR : Integrable (fun z ↦ ‖C z‖ ^ 2 + ‖R z‖ ^ 2) P := hiC.add hiR
  have hiX : Integrable (fun z ↦ 2 * (C z * star (R z)).re) P := by
    simpa [RCLike.re_eq_complex_re] using (hC_mem.integrable_mul hR_mem.star).re.const_mul 2
  rw [pAvePattern_def, pAveComPattern_def, pAveSenPattern_def]
  change ∫ z, ‖∑ m : Fin M, star (ulaResponse d lam (θVec m) N) ⬝ᵥ
      txAPVec ρ ρt β Φ S W d lam θ a ηc ηs z.1 z.2.1 z.2.2.1 m‖ ^ 2 ∂P =
    ∫ z, ‖C z‖ ^ 2 ∂P + ∫ z, ‖R z‖ ^ 2 ∂P
  simp_rw [hsum, hsplit]; rw [integral_add hiCR hiX, integral_add hiC hiR, hcross_re, add_zero]

/-! ### Closed-Form Communication Distortion via Lemma 1 (`eq:Pavcom`, `L800–825`) -/

private lemma measurable_matrix_inv_local (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Measurable (fun W : Matrix κ κ ℂ ↦ W⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private noncomputable def zfUnitVec {N K' : ℕ} (j : Fin K')
    (Z : Matrix (Fin N) (Fin K') ℂ) : Fin N → ℂ :=
  Z *ᵥ ((Zᴴ * Z)⁻¹ *ᵥ Pi.single j 1)

private lemma measurable_zfUnitVec {N K' : ℕ} (j : Fin K') :
    Measurable (zfUnitVec (N := N) j) := by
  have hgram : Measurable (fun Z : Matrix (Fin N) (Fin K') ℂ ↦ (Zᴴ * Z)⁻¹) := by
    refine (measurable_matrix_inv_local (Fin K')).comp (Measurable.of_eval_matrix _ fun _ _ ↦ ?_)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum Finset.univ fun _ _ ↦
      (continuous_star.measurable.comp Matrix.measurable_apply).mul Matrix.measurable_apply
  refine measurable_pi_iff.mpr fun _ ↦ ?_
  simp only [zfUnitVec, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply.mul
    (Finset.measurable_sum Finset.univ fun _ _ ↦
      (Matrix.measurable_apply.comp hgram).mul measurable_const)

/-- Zero-mean property of the PZF precoding vector: `𝔼[t^{ZF-Com}_{mk}] = 0` (`L800–815`). -/
theorem integral_zfPrecoder_eq_zero {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (S : Fin M → Finset (Fin K))
    (m : Fin M) {k : Fin K} (hk : k ∈ S m) (hcard : (S m).card < N)
    (hτ : 0 < τt) (hρt : 0 < ρt) (hβ : ∀ k' ∈ S m, 0 < β m k') :
    ∫ ω : UplinkPilotSpace M K τt N,
      zfPrecoder ρt β Φ S ω m k ∂uplinkPilotMeasure M K τt N = 0 := by
  let P := uplinkPilotMeasure M K τt N
  let γ := fun k' ↦ mmseGain (τt : ℝ) ρt (β m k')
  have hγ : ∀ k' ∈ S m, 0 < γ k' := fun k' hk' ↦
    mmseGain_pos (Nat.cast_pos.mpr hτ) hρt (hβ k' hk')
  let j := strongIndex (S m) hk
  have hae := ae_zfPrecoder_eq_normalized (N := N) ρt β hΦ S m hk hcard.le hτ hρt hβ
  have hlaw := hasLaw_normalizedEstimateMatrix (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ S m hρt.le (fun k' hk' ↦ (hβ k' hk').le) hγ
  let μ := stdComplexGaussianMatrix N (S m).card
  let U : Matrix (Fin N) (Fin N) ℂ := -1
  have hUU : U * Uᴴ = 1 := by simp [U]
  have hmU : Measurable (fun Z : Matrix (Fin N) (Fin (S m).card) ℂ ↦ U * Z) := by
    refine Measurable.of_eval_matrix _ fun _ _ ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply
  have hneg (Z : Matrix (Fin N) (Fin (S m).card) ℂ) : zfUnitVec j (U * Z) = -zfUnitVec j Z := by
    have hgram : (U * Z)ᴴ * (U * Z) = Zᴴ * Z := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U Z]; simp [U]
    rw [zfUnitVec, zfUnitVec, hgram]; simp [U, Matrix.neg_mulVec]
  have hmap := integral_map hmU.aemeasurable (measurable_zfUnitVec j).aestronglyMeasurable (μ := μ)
  rw [map_mul_left_stdComplexGaussianMatrix N (S m).card hUU] at hmap
  simp_rw [hneg, integral_neg] at hmap
  have hZ0 : ∫ Z, zfUnitVec (N := N) j Z ∂μ = 0 := by
    have h2 : (2 : ℝ) • ∫ Z, zfUnitVec (N := N) j Z ∂μ = 0 := by
      rw [two_smul]
      calc ∫ Z, zfUnitVec (N := N) j Z ∂μ + ∫ Z, zfUnitVec (N := N) j Z ∂μ
          = ∫ Z, zfUnitVec (N := N) j Z ∂μ + -∫ Z, zfUnitVec (N := N) j Z ∂μ :=
            congrArg (_ + ·) hmap
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hmap_u :=
    integral_map hlaw.aemeasurable (measurable_zfUnitVec j).aestronglyMeasurable (μ := P)
  rw [hlaw.map_eq, hZ0] at hmap_u
  have hzf_eq : (fun ω : UplinkPilotSpace M K τt N ↦ zfPrecoder ρt β Φ S ω m k) =ᵐ[P]
      fun ω ↦ (Real.sqrt (γ k) : ℂ) • zfUnitVec j (normalizedEstimateMatrix ρt β Φ S ω m) := by
    filter_upwards [hae] with ω hω; exact hω
  rw [integral_congr_ae hzf_eq, integral_smul, ← hmap_u, smul_zero]

private lemma integral_mrPrecoder_eq_zero {M K τt N : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (m : Fin M) (k : Fin K)
    (hρt : 0 ≤ ρt) (hβ : 0 ≤ β m k) :
    ∫ ω : UplinkPilotSpace M K τt N,
      mrPrecoder ρt β Φ ω m k ∂uplinkPilotMeasure M K τt N = 0 := by
  have hint : Integrable (fun ω : UplinkPilotSpace M K τt N ↦ mrPrecoder ρt β Φ ω m k)
      (uplinkPilotMeasure M K τt N) := integrable_pi_iff.mpr fun n ↦
    (memLp_mrPrecoder_coord ρt β hΦ m k hρt hβ n).integrable one_le_two
  ext n
  have hproj := ((ContinuousLinearMap.proj n : (Fin N → ℂ) →L[ℝ] ℂ).integral_comp_comm hint).symm
  simp only [ContinuousLinearMap.proj_apply] at hproj
  rw [hproj, Pi.zero_apply]
  have hU := hasLaw_gHat (M := M) (K := K) (τt := τt) (N := N) ρt β hΦ hρt hβ
  have hintC : Integrable (id : (Fin N → ℂ) → Fin N → ℂ)
      (properComplexGaussianMeasure 0 ((mmseGain (τt : ℝ) ρt (β m k) : ℂ) • 1)) := by
    rw [show (id : (Fin N → ℂ) → Fin N → ℂ) = fun z ↦ ∑ j : Fin N, z j • Pi.single j (1 : ℂ)
      from funext fun z ↦ by ext j; simp [Finset.sum_apply, Pi.single_apply]]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      ((memLp_apply_properComplexGaussianMeasure 0 _ j 1 (by simp)).integrable le_rfl).smul_const _
  have h0 : ∫ z : Fin N → ℂ, z n ∂properComplexGaussianMeasure 0
      ((mmseGain (τt : ℝ) ρt (β m k) : ℂ) • 1) = 0 := by
    simpa [integral_id_properComplexGaussianMeasure] using
      (ContinuousLinearMap.proj n : (Fin N → ℂ) →L[ℝ] ℂ).integral_comp_comm hintC
  simp_rw [mrPrecoder_apply]
  exact (hU.integral_comp (continuous_apply n).aestronglyMeasurable).trans h0

private lemma integral_normSq_dotProduct_zfPrecoder {M K τt N : ℕ} (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    (S : Fin M → Finset (Fin K)) (m : Fin M) {k : Fin K} (hk : k ∈ S m)
    (hcard : (S m).card < N) (hτ : 0 < τt) (hρt : 0 < ρt) (hβ : ∀ k' ∈ S m, 0 < β m k')
    (d lam θ : ℝ) :
    ∫ ω : UplinkPilotSpace M K τt N,
        ‖star (ulaResponse d lam θ N) ⬝ᵥ zfPrecoder ρt β Φ S ω m k‖ ^ 2
        ∂uplinkPilotMeasure M K τt N =
      mmseGain (τt : ℝ) ρt (β m k) / ((N : ℝ) - ((S m).card : ℝ)) := by
  let u := ulaResponse d lam θ N
  let Q : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ (star u ⬝ᵥ (A *ᵥ u)).re
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r A ↦ by
          simp only [RingHom.id_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
            Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            sub_zero] }
  have hquad (v : Fin N → ℂ) : ‖star u ⬝ᵥ v‖ ^ 2 = Q (outerProdVec v) := by
    have hmul : star u ⬝ᵥ (outerProdVec v *ᵥ u) = (star u ⬝ᵥ v) * star (star u ⬝ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, outerProdVec_apply, Pi.star_apply, star_sum,
        star_mul', star_star]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    change _ = (star u ⬝ᵥ (outerProdVec v *ᵥ u)).re
    rw [hmul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hint := integrable_zfPrecoder_outerProd (M := M) (K := K) (τt := τt) (N := N)
    ρt β hΦ S m hk hcard hτ hρt hβ
  have hcomm := Q.integral_comp_comm hint
  change ∫ ω, ‖star u ⬝ᵥ zfPrecoder ρt β Φ S ω m k‖ ^ 2 ∂uplinkPilotMeasure M K τt N = _
  simp_rw [hquad]
  rw [hcomm, integral_zfPrecoder_outerProd ρt β hΦ S m hk hcard hτ hρt hβ]
  change (star u ⬝ᵥ ((((mmseGain (τt : ℝ) ρt (β m k) / ((N : ℝ) * ((N : ℝ) - ((S m).card :
      ℝ))) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ u)).re = _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    star_ulaResponse_dotProduct_self]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le _) hcard).ne'
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero]
  field_simp [hNne]

private lemma integral_normSq_dotProduct_mrPrecoder {M K τt N : ℕ} (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    (m : Fin M) (k : Fin K) (hρt : 0 ≤ ρt) (hβ : 0 ≤ β m k) (d lam θ : ℝ) :
    ∫ ω : UplinkPilotSpace M K τt N,
        ‖star (ulaResponse d lam θ N) ⬝ᵥ mrPrecoder ρt β Φ ω m k‖ ^ 2
        ∂uplinkPilotMeasure M K τt N =
      (N : ℝ) * mmseGain (τt : ℝ) ρt (β m k) := by
  let γ := mmseGain (τt : ℝ) ρt (β m k)
  let u := ulaResponse d lam θ N
  have hU := hasLaw_gHat (M := M) (K := K) (τt := τt) (N := N) ρt β hΦ hρt hβ
  have horth (i j : Fin N) : ∫ ω, gHat ρt β Φ ω m k i * star (gHat ρt β Φ ω m k j)
      ∂uplinkPilotMeasure M K τt N = if i = j then (γ : ℂ) else 0 := by
    have hc : ∫ ω, gHat ρt β Φ ω m k i * star (gHat ρt β Φ ω m k j)
        ∂uplinkPilotMeasure M K τt N =
        ∫ z : Fin N → ℂ, z i * star (z j) ∂properComplexGaussianMeasure 0 ((γ : ℂ) • 1) := by
      simpa [Function.comp_def] using hU.integral_comp
        (by fun_prop : Continuous fun z : Fin N → ℂ ↦ z i * star (z j)).aestronglyMeasurable
    have hij := integral_mul_conj_sub_properComplexGaussianMeasure 0
      (Matrix.PosDef.one.posSemidef.smul
        (Complex.zero_le_real.mpr (mmseGain_nonneg (Nat.cast_nonneg τt) hρt hβ))) i j
    simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij
    simpa [γ] using hc.trans hij
  have hres := integral_normSq_sum_mul_orthog (fun n _ ↦ star (u n))
    (fun n ω ↦ gHat ρt β Φ ω m k n) (fun _ ↦ γ) (fun _ ↦ memLp_const _)
    (fun n ↦ memLp_hasLaw_coord hU n) (fun _ _ ↦ indepFun_const_left _ _) horth
  have hdot (ω : UplinkPilotSpace M K τt N) :
      star (ulaResponse d lam θ N) ⬝ᵥ mrPrecoder ρt β Φ ω m k =
        ∑ n : Fin N, star (u n) * gHat ρt β Φ ω m k n := by
    simp only [dotProduct, Pi.star_apply, mrPrecoder_apply, u]
  simp_rw [hdot]
  rw [hres.2]; dsimp only [u, γ]
  simp_rw [integral_const, probReal_univ, one_smul, norm_star, norm_ulaResponse_apply, one_pow,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Closed-form communication spatial beampattern distortion (`Eq. (24)`, `eq:Pavcom`, `L817–822`):
`P^{ave}_{Com}(θ_{t,m∈M}) = ρ ∑_m ∑_k a_m η^c_{mk} γ_{mk} ν_{mk}`. -/
theorem pAveComPattern_eq_pAveComClosed {M K L τt : ℕ} (N : ℕ) (ρ ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (d lam : ℝ) (θVec : Fin M → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k, 0 < β m k)
    (ha : ∀ m, 0 ≤ a m) (hηc : ∀ m k, 0 ≤ ηc m k)
    (hxc_mem : ∀ k, MemLp (id : ℂ → ℂ) 2 (μxc k))
    (hxc_mean : ∀ k, ∫ w : ℂ, w ∂μxc k = 0)
    (hxc_var : ∀ k, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1) :
    pAveComPattern N ρ ρt β Φ S W d lam θVec a ηc μxc μxr =
      pAveComClosed ρ S W N a ηc (fun m k ↦ mmseGain (τt : ℝ) ρt (β m k)) := by
  let P := downlinkSignalMeasure M K L τt N μxc μxr
  let Ppil := uplinkPilotMeasure M K τt N
  let A (k : Fin K) (ω : UplinkPilotSpace M K τt N) : ℂ := ∑ m : Fin M,
    (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
      (star (ulaResponse d lam (θVec m) N) ⬝ᵥ pzfPrecoder ρt β Φ S ω m k)
  have hinner (z : DownlinkSignalSpace M K L τt N) :
      (∑ m : Fin M, (Real.sqrt (a m) : ℂ) *
        (star (ulaResponse d lam (θVec m) N) ⬝ᵥ txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m)) =
        ∑ k : Fin K, A k z.1 * z.2.1 k := by
    have hm (m : Fin M) : (Real.sqrt (a m) : ℂ) *
        (star (ulaResponse d lam (θVec m) N) ⬝ᵥ txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m) =
        ∑ k : Fin K, (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
          (star (ulaResponse d lam (θVec m) N) ⬝ᵥ pzfPrecoder ρt β Φ S z.1 m k) * z.2.1 k := by
      rw [txComVec_eq_sum_pzfPrecoder ρ ρt β Φ hP ηc z.1 z.2.1 m,
        dotProduct_finset_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul]
      calc (Real.sqrt (a m) : ℂ) * (((Real.sqrt (ρ * ηc m k) : ℂ) * z.2.1 k) *
            (star (ulaResponse d lam (θVec m) N) ⬝ᵥ pzfPrecoder ρt β Φ S z.1 m k))
          = ((Real.sqrt (a m) : ℂ) * (Real.sqrt (ρ * ηc m k) : ℂ)) *
              (star (ulaResponse d lam (θVec m) N) ⬝ᵥ pzfPrecoder ρt β Φ S z.1 m k) *
              z.2.1 k := by ring
        _ = (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
              (star (ulaResponse d lam (θVec m) N) ⬝ᵥ pzfPrecoder ρt β Φ S z.1 m k) *
              z.2.1 k := by
            rw [← Complex.ofReal_mul, ← Real.sqrt_mul (ha m), ← mul_assoc]
    simp_rw [hm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ by simp only [A, Finset.sum_mul]
  have hmA (k : Fin K) : Measurable (A k) :=
    Finset.measurable_sum Finset.univ fun m _ ↦ measurable_const.mul
      (Finset.measurable_sum Finset.univ fun n _ ↦ measurable_const.mul
        ((measurable_pi_apply n).comp (measurable_pzfPrecoder ρt β Φ S m k)))
  have hmemA (k : Fin K) : MemLp (A k) 2 Ppil :=
    memLp_finsetSum Finset.univ fun m _ ↦
      (memLp_finsetSum Finset.univ fun n _ ↦
        (memLp_pzfPrecoder_coord ρt β hΦ S hN hτ hρt hβ m k n).const_mul _).const_mul _
  have houter := (integral_normSq_sum_pilot_xc (τt := τt) (N := N) μxc μxr hxc_mem hxc_mean
    hxc_var A hmA hmemA).2
  have hinner_k (k : Fin K) :
      ∫ ω : UplinkPilotSpace M K τt N, ‖A k ω‖ ^ 2 ∂Ppil =
        ∑ m : Fin M, (a m * ρ * ηc m k) *
          (mmseGain (τt : ℝ) ρt (β m k) * νCoeff S W N m k) := by
    let Z (m : Fin M) (ω : UplinkPilotSpace M K τt N) : ℂ :=
      (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
        (star (ulaResponse d lam (θVec m) N) ⬝ᵥ pzfPrecoder ρt β Φ S ω m k)
    have hZ_mem (m : Fin M) : MemLp (Z m) 2 Ppil :=
      (memLp_finsetSum Finset.univ fun n _ ↦
        (memLp_pzfPrecoder_coord ρt β hΦ S hN hτ hρt hβ m k n).const_mul _).const_mul _
    choose f hf heq using fun m ↦ pzfPrecoder_eq_comp_eval (N := N) ρt β Φ S m k
    have hZ_ind : iIndepFun Z Ppil := by
      rw [show Z = fun m ω ↦ (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
          (star (ulaResponse d lam (θVec m) N) ⬝ᵥ f m (ω m)) from
        funext fun m ↦ funext fun ω ↦ by simp only [Z, heq]]
      exact (iIndepFun_ap_uplinkPilotMeasure (M := M) (K := K) (τt := τt) (N := N)).comp
        (fun m x ↦ (Real.sqrt (a m * ρ * ηc m k) : ℂ) *
          (star (ulaResponse d lam (θVec m) N) ⬝ᵥ f m x))
        fun m ↦ measurable_const.mul (Finset.measurable_sum Finset.univ fun n _ ↦
          measurable_const.mul ((measurable_pi_apply n).comp (hf m)))
    have hZ_mean (m : Fin M) : ∫ ω, Z m ω ∂Ppil = 0 := by
      let u := ulaResponse d lam (θVec m) N
      let clm : (Fin N → ℂ) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ star u ⬝ᵥ v, map_add' := fun _ _ ↦ dotProduct_add _ _ _
          map_smul' := fun r v ↦ by simp [dotProduct_smul] }
      have hint_pzf : Integrable (fun ω ↦ pzfPrecoder ρt β Φ S ω m k) Ppil :=
        integrable_pi_iff.mpr fun n ↦
          (memLp_pzfPrecoder_coord ρt β hΦ S hN hτ hρt hβ m k n).integrable one_le_two
      have h0 : ∫ ω, pzfPrecoder ρt β Φ S ω m k ∂Ppil = 0 := by
        by_cases hk : k ∈ S m
        · simp only [pzfPrecoder_def, hk, ↓reduceIte]
          exact integral_zfPrecoder_eq_zero ρt β hΦ S m hk (hN m) hτ hρt (fun j _ ↦ hβ m j)
        · simp only [pzfPrecoder_def, hk, ↓reduceIte]
          exact integral_mrPrecoder_eq_zero ρt β hΦ m k hρt.le (hβ m k).le
      have hdot0 : ∫ ω, star u ⬝ᵥ pzfPrecoder ρt β Φ S ω m k ∂Ppil = 0 := by
        change ∫ ω, clm (pzfPrecoder ρt β Φ S ω m k) ∂Ppil = 0
        rw [clm.integral_comp_comm hint_pzf, h0, map_zero]
      dsimp only [Z]; rw [integral_const_mul, hdot0, mul_zero]
    have hAZ (ω : UplinkPilotSpace M K τt N) : A k ω = ∑ m : Fin M, Z m ω := rfl
    simp_rw [hAZ]
    rw [integral_normSq_sum_of_iIndepFun_mean_zero hZ_mem hZ_ind hZ_mean]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hnn : 0 ≤ a m * ρ * ηc m k := mul_nonneg (mul_nonneg (ha m) hρ) (hηc m k)
    simp_rw [Z, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hnn, integral_const_mul]; congr 1
    by_cases hk : k ∈ S m
    · have hkW : k ∉ W m := (hP.mem_weak_iff m k).not.mpr (not_not.mpr hk)
      simp only [pzfPrecoder_def, hk, ↓reduceIte]
      rw [integral_normSq_dotProduct_zfPrecoder ρt β hΦ S m hk (hN m) hτ hρt
          (fun j _ ↦ hβ m j) d lam (θVec m), νCoeff_def, δStrong_of_mem hk,
        δWeak_of_not_mem hkW]; ring
    · have hkW : k ∈ W m := (hP.mem_weak_iff m k).mpr hk
      simp only [pzfPrecoder_def, hk, ↓reduceIte]
      rw [integral_normSq_dotProduct_mrPrecoder ρt β hΦ m k hρt.le (hβ m k).le d lam (θVec m),
        νCoeff_def, δStrong_of_not_mem hk, δWeak_of_mem hkW]; ring
  dsimp only [Ppil] at hinner_k
  rw [pAveComPattern_def]
  change ∫ z, ‖∑ m : Fin M, (Real.sqrt (a m) : ℂ) *
      (star (ulaResponse d lam (θVec m) N) ⬝ᵥ txComVec ρ ρt β Φ S W ηc z.1 z.2.1 m)‖ ^ 2 ∂P = _
  simp_rw [hinner]; rw [houter]; simp_rw [hinner_k]
  rw [Finset.sum_comm, pAveComClosed_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Angle independence of the communication spatial beampattern distortion (`L776–779`, `L855`). -/
theorem pAveComPattern_angle_independent {M K L τt : ℕ} (N : ℕ) (ρ ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (d lam : ℝ) (θVec₁ θVec₂ : Fin M → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l, IsProbabilityMeasure (μxr m l)]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 ≤ ρ) (hβ : ∀ m k, 0 < β m k)
    (ha : ∀ m, 0 ≤ a m) (hηc : ∀ m k, 0 ≤ ηc m k)
    (hxc_mem : ∀ k, MemLp (id : ℂ → ℂ) 2 (μxc k))
    (hxc_mean : ∀ k, ∫ w : ℂ, w ∂μxc k = 0)
    (hxc_var : ∀ k, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1) :
    pAveComPattern N ρ ρt β Φ S W d lam θVec₁ a ηc μxc μxr =
      pAveComPattern N ρ ρt β Φ S W d lam θVec₂ a ηc μxc μxr := by
  rw [pAveComPattern_eq_pAveComClosed N ρ ρt β hΦ hP hN d lam θVec₁ a ηc μxc μxr
      hτ hρt hρ hβ ha hηc hxc_mem hxc_mean hxc_var,
    pAveComPattern_eq_pAveComClosed N ρ ρt β hΦ hP hN d lam θVec₂ a ηc μxc μxr
      hτ hρt hρ hβ ha hηc hxc_mem hxc_mean hxc_var]

end Papers.arxiv_2404_17263
