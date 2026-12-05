module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lubicz, Maciej Skorski, "Quantifying
   Jitter Transfer for Differential Measurement: Enhancing Security of Oscillator-Based TRNGs",
   arXiv:2410.08259 (v1), https://arxiv.org/abs/2410.08259. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.LevyCiesielski
public import Papers.arxiv_2410_08259.ClockPeriodStopping
public import Papers.arxiv_2410_08259.MixtureAndNIG

import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Distributions.InverseGaussian.Transforms
import TauCeti.Probability.Process.HittingTime

/-!
# Analytical Distributions of Oscillator Rising Edges and Sampled Phases

Stochastic oscillator model, rising-edge first-passage times, clock-period increments, and exact
sampled-phase distributions from Sections 2.1–2.2 and Appendices A.1–A.2 of David Lubicz and
Maciej Skorski, *Quantifying Jitter Transfer for Differential Measurement: Enhancing Security of
Oscillator-Based TRNGs* (`arXiv:2410.08259v1`):
* **Section 2.1 Oscillator and Bit-Sampling Model** (`eq:model`, `eq:bit_model`, lines 96–106):
  1-periodic square wave `squareWave`, Wiener-driven oscillator phase `oscillatorPhase` and signal
  `oscillatorSignal`, footnote 1 phase-noise standard deviation `√t σ` (`sqrt_variance_phaseNoise`),
  rising-edge hitting times `risingEdgeTime` / `risingEdgeTimeReal`, clock periods
  `clockPeriodReal`, sampled phases `sampledPhase`, and sampled bits `sampledBit`.
* **Section 2.2 Theorem 1 & Appendix A.1** (`thm:main`, lines 144–173, 712–775):
  exact Inverse Gaussian law of `risingEdgeTimeReal` (Eq. (5)), pathwise and strong-Markov
  reduction of the clock period `clockPeriodReal = T_{k+1} - T_k` to the first-passage time of the
  post-`T_k` shifted Brownian motion `shiftedBrownian` and its exact Inverse Gaussian law (Eq. (6)),
  and the variance-mean mixture and Normal-Inverse Gaussian (`nigMeasure`) laws of the sampled
  phase and one-cycle phase increment (Eqs. (4), (7)–(9)).
* **Section 2.2 Corollaries 1 & 2, Example 1, & Appendix A.2** (`cor:mean_variance`,
  `cor:relating_jitters`, lines 176–197, 777–782):
  closed-form expectations and variances of `T_k`, `T_{k+1} - T_k`, `Φ₁(T_k)`, and
  `Φ₁(T_{k+1}) - Φ₁(T_k)`, the phase-noise / time-jitter identity `Var[T] / E[T]² = σ² / f`,
  Example 1 phase-variance relation, and a concrete Wiener-space witness on
  `levyCiesielskiStdMeasure`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_08259

open TauCeti.Probability

/-! ### Section 1: Oscillator Phase, Square-Wave Signal, and Bit-Sampling Model (Section 2.1) -/

/-- 1-periodic square wave on `ℝ` with duty cycle `α ∈ (0, 1)` (`main.tex`, Eq. (1), line 101,
and Algorithm 1, line 425). -/
noncomputable def squareWave (α x : ℝ) : ℝ :=
  if Int.fract x < α then 1 else 0

theorem squareWave_def (α x : ℝ) : squareWave α x = if Int.fract x < α then 1 else 0 := rfl

/-- The square wave `squareWave α` has period `1` (`main.tex`, line 101). -/
@[simp]
theorem squareWave_add_one (α x : ℝ) : squareWave α (x + 1) = squareWave α x := by
  simp [squareWave_def, Int.fract_add_one]

/-- The square wave `squareWave α` is invariant under integer shifts (`main.tex`, line 101). -/
@[simp]
theorem squareWave_add_intCast (α x : ℝ) (m : ℤ) :
    squareWave α (x + (m : ℝ)) = squareWave α x := by
  simp [squareWave_def, Int.fract_add_intCast]

/-- The square wave `squareWave α` takes values in `{1, 0}`. -/
theorem squareWave_eq_one_or_zero (α x : ℝ) : squareWave α x = 1 ∨ squareWave α x = 0 := by
  rw [squareWave_def]; split_ifs <;> simp

/-- Cumulative phase `Φ(t, ω) = ϕ + f t + σ W_t(ω)` of a noisy oscillator with initial phase `ϕ`,
frequency `f`, and Wiener phase-noise volatility `σ` (`main.tex`, Eqs. (1)–(2), lines 97–101). -/
def oscillatorPhase {Ω : Type*} (ϕ f σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ϕ + driftedBrownian f σ W t ω

/-- Square-wave output signal `s(t, ω) = w(ϕ + f t + σ W_t(ω))` of a noisy oscillator
(`main.tex`, Eqs. (1)–(2), lines 97–101). -/
noncomputable def oscillatorSignal {Ω : Type*} (α ϕ f σ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  squareWave α (oscillatorPhase ϕ f σ W t ω)

theorem oscillatorPhase_def {Ω : Type*} (ϕ f σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    oscillatorPhase ϕ f σ W t ω = ϕ + driftedBrownian f σ W t ω := rfl

@[simp]
theorem oscillatorPhase_apply {Ω : Type*} (ϕ f σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    oscillatorPhase ϕ f σ W t ω = ϕ + (f * (t : ℝ) + σ * W t ω) := rfl

theorem oscillatorSignal_def {Ω : Type*} (α ϕ f σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    oscillatorSignal α ϕ f σ W t ω = squareWave α (oscillatorPhase ϕ f σ W t ω) := rfl

/-- At `t = 0`, an oscillator whose driving Wiener path starts at `0` has phase `ϕ`. -/
theorem oscillatorPhase_zero {Ω : Type*} (ϕ f σ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (h0 : W 0 ω = 0) :
    oscillatorPhase ϕ f σ W 0 ω = ϕ := by simp [oscillatorPhase_apply, h0]

/-- Sample-path continuity of `oscillatorPhase` from path continuity of `W`. -/
theorem continuous_oscillatorPhase {Ω : Type*} (ϕ f σ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) : Continuous (fun t ↦ oscillatorPhase ϕ f σ W t ω) :=
  continuous_const.add (continuous_driftedBrownian f σ hcont)

/-- `oscillatorPhase ϕ f σ W` is adapted to `ℱ` whenever `W` is adapted to `ℱ`. -/
theorem adapted_oscillatorPhase {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (ϕ f σ : ℝ) {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W) : Adapted ℱ (oscillatorPhase ϕ f σ W) :=
  fun t ↦ (adapted_driftedBrownian f σ hW t).const_add ϕ

/-- Borel measurability of `oscillatorPhase ϕ f σ W t` from measurability of `W t`. -/
@[fun_prop]
theorem measurable_oscillatorPhase {Ω : Type*} [MeasurableSpace Ω] (ϕ f σ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, Measurable (W t)) (t : ℝ≥0) :
    Measurable (oscillatorPhase ϕ f σ W t) :=
  (measurable_driftedBrownian f σ hW t).const_add ϕ

/-- The Wiener phase noise `ξ_t(ω) = σ * W_t(ω)` has mean `0` (`main.tex`, line 101). -/
theorem integral_phaseNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (σ : ℝ) (t : ℝ≥0) :
    ∫ ω, σ * W t ω ∂P = 0 := by
  have hlaw := hW.hasLaw_eval t
  have hmap := integral_map hlaw.aemeasurable aestronglyMeasurable_id
  simp only [hlaw.map_eq, id_eq, integral_id_gaussianReal] at hmap
  rw [integral_const_mul, ← hmap, mul_zero]

/-- The Wiener phase noise `ξ_t(ω) = σ * W_t(ω)` has variance `σ ^ 2 * t`
(`main.tex`, Footnote 1, line 101). -/
theorem variance_phaseNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (σ : ℝ) (t : ℝ≥0) :
    variance (fun ω ↦ σ * W t ω) P = σ ^ 2 * (t : ℝ) := by
  have hlaw := hW.hasLaw_eval t
  have hmap := variance_map aemeasurable_id hlaw.aemeasurable
  rw [hlaw.map_eq, variance_id_gaussianReal, Function.id_comp] at hmap
  rw [variance_const_mul, ← hmap]

/-- **Footnote 1 phase-noise standard deviation** (`main.tex`, line 101): for `0 ≤ σ`, the standard
deviation of the phase noise `ξ_t(ω) = σ * W_t(ω)` equals `√t * σ`. -/
theorem sqrt_variance_phaseNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ≥0) :
    √(variance (fun ω ↦ σ * W t ω) P) = √(t : ℝ) * σ := by
  rw [variance_phaseNoise hW σ t, mul_comm (σ ^ 2), Real.sqrt_mul t.coe_nonneg, Real.sqrt_sq hσ]

/-- First-passage time `T_k ∈ WithTop ℝ≥0` of the clock oscillator phase
`Φ₀(t) = ϕ₀ + f₀ t + σ₀ W₀(t)` to level `k` (`main.tex`, Eq. (3) / `eq:bit_model`, line 105). -/
noncomputable def risingEdgeTime {Ω : Type*} (ϕ₀ f₀ σ₀ : ℝ) (W₀ : ℝ≥0 → Ω → ℝ)
    (k : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  levelPassageTime (oscillatorPhase ϕ₀ f₀ σ₀ W₀) k ω

/-- Real-valued finite part of the `k`-th rising-edge time `T_k` (`main.tex`, Eq. (3), line 105). -/
noncomputable def risingEdgeTimeReal {Ω : Type*} (ϕ₀ f₀ σ₀ : ℝ) (W₀ : ℝ≥0 → Ω → ℝ)
    (k : ℝ) (ω : Ω) : ℝ :=
  (((risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0 : ℝ≥0) : ℝ)

/-- Duration `T_{k+1} - T_k` of the `k`-th clock cycle (`main.tex`, Eq. (6) & Corollary 2,
lines 158, 188). -/
noncomputable def clockPeriodReal {Ω : Type*} (ϕ₀ f₀ σ₀ : ℝ) (W₀ : ℝ≥0 → Ω → ℝ)
    (k : ℝ) (ω : Ω) : ℝ :=
  risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ (k + 1) ω - risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω

/-- Phase `Φ₁(T_k)` of the sampled oscillator `O₁` at the `k`-th rising edge `T_k` of `O₀`
(`main.tex`, Theorem 1, Eq. (4), line 148). -/
noncomputable def sampledPhase {Ω : Type*} (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ : ℝ)
    (W₀ W₁ : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) : ℝ :=
  oscillatorPhase ϕ₁ f₁ σ₁ W₁ ((risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0) ω

/-- Bit `b_k = s₁(T_k)` generated by sampling `O₁` at the `k`-th rising edge `T_k` of `O₀`
(`main.tex`, Eq. (3) / `eq:bit_model`, line 105). -/
noncomputable def sampledBit {Ω : Type*} (α ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ : ℝ)
    (W₀ W₁ : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) : ℝ :=
  oscillatorSignal α ϕ₁ f₁ σ₁ W₁ ((risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0) ω

theorem risingEdgeTime_def {Ω : Type*} (ϕ₀ f₀ σ₀ : ℝ) (W₀ : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) :
    risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω = levelPassageTime (oscillatorPhase ϕ₀ f₀ σ₀ W₀) k ω := rfl
theorem risingEdgeTimeReal_def {Ω : Type*} (ϕ₀ f₀ σ₀ : ℝ) (W₀ : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) :
    risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω =
      (((risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0 : ℝ≥0) : ℝ) := rfl
theorem clockPeriodReal_def {Ω : Type*} (ϕ₀ f₀ σ₀ : ℝ) (W₀ : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) :
    clockPeriodReal ϕ₀ f₀ σ₀ W₀ k ω =
      risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ (k + 1) ω - risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω := rfl
theorem sampledPhase_def {Ω : Type*} (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ : ℝ)
    (W₀ W₁ : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) :
    sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω =
      oscillatorPhase ϕ₁ f₁ σ₁ W₁ ((risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0) ω := rfl
theorem sampledBit_def {Ω : Type*} (α ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ : ℝ)
    (W₀ W₁ : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) :
    sampledBit α ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω =
      oscillatorSignal α ϕ₁ f₁ σ₁ W₁ ((risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0) ω := rfl

/-- The sampled bit `b_k = s₁(T_k)` is the square wave applied to the sampled phase `Φ₁(T_k)`
(`main.tex`, Eqs. (2)–(3), lines 99–105). -/
theorem sampledBit_eq_squareWave_sampledPhase {Ω : Type*} (α ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ : ℝ)
    (W₀ W₁ : ℝ≥0 → Ω → ℝ) (k : ℝ) (ω : Ω) :
    sampledBit α ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω =
      squareWave α (sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω) := rfl

/-! ### Section 2: Theorem 1 & Appendix A.1 — Exact Rising-Edge, Clock-Period, and Phase Laws -/

/-- Pointwise equivalence between `k ≤ Φ₀(t)` and `((k - ϕ₀) / σ₀) ≤ W^{f₀ / σ₀, 1}_t` for `0 < σ₀`
(`main.tex`, Appendix A.1, lines 716–719). -/
theorem le_oscillatorPhase_iff_le_driftedBrownian {Ω : Type*} (ϕ₀ f₀ : ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) (W₀ : ℝ≥0 → Ω → ℝ) (k : ℝ) (t : ℝ≥0) (ω : Ω) :
    k ≤ oscillatorPhase ϕ₀ f₀ σ₀ W₀ t ω ↔
      (k - ϕ₀) / σ₀ ≤ driftedBrownian (f₀ / σ₀) 1 W₀ t ω := by
  rw [oscillatorPhase_apply, driftedBrownian_apply, div_le_iff₀ hσ₀]
  have hmul : (f₀ / σ₀ * (t : ℝ) + 1 * W₀ t ω) * σ₀ = f₀ * (t : ℝ) + σ₀ * W₀ t ω := by
    field_simp [hσ₀.ne']
  rw [hmul, sub_le_iff_le_add']

private lemma levelPassageTime_congr_iff {Ω : Type*} {X Y : ℝ≥0 → Ω → ℝ} {a b : ℝ} {ω : Ω}
    (h : ∀ t, a ≤ X t ω ↔ b ≤ Y t ω) :
    levelPassageTime X a ω = levelPassageTime Y b ω := by
  have h' : ∀ t, X t ω ∈ Ici a ↔ Y t ω ∈ Ici b := fun t ↦ h t
  have hset : {j | 0 ≤ j ∧ X j ω ∈ Ici a} = {j | 0 ≤ j ∧ Y j ω ∈ Ici b} := by
    ext j; simp only [mem_ofPred_eq, h' j]
  have hex : (∃ j, 0 ≤ j ∧ X j ω ∈ Ici a) ↔ (∃ j, 0 ≤ j ∧ Y j ω ∈ Ici b) :=
    exists_congr fun j ↦ and_congr_right' (h' j)
  rw [levelPassageTime_def, levelPassageTime_def, hittingAfter_def, hittingAfter_def]
  dsimp only
  rw [hset]
  by_cases hx : ∃ j, 0 ≤ j ∧ X j ω ∈ Ici a
  · rw [ite_eq_left hx, ite_eq_left (hex.mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (mt hex.mpr hx)]

/-- **Reduction of `risingEdgeTime` to unit-volatility `driftedBrownian`** (`main.tex`,
Appendix A.1, lines 716–719): for `0 < σ₀`, `T_k` is the first-passage time of
`driftedBrownian (f₀ / σ₀) 1 W₀` to level `(k - ϕ₀) / σ₀`. -/
theorem risingEdgeTime_eq_levelPassageTime_driftedBrownian {Ω : Type*} (ϕ₀ f₀ : ℝ) {σ₀ : ℝ}
    (W₀ : ℝ≥0 → Ω → ℝ) (k : ℝ) (hσ₀ : 0 < σ₀) :
    risingEdgeTime ϕ₀ f₀ σ₀ W₀ k =
      levelPassageTime (driftedBrownian (f₀ / σ₀) 1 W₀) ((k - ϕ₀) / σ₀) := by
  ext ω; exact levelPassageTime_congr_iff
    (fun t ↦ le_oscillatorPhase_iff_le_driftedBrownian ϕ₀ f₀ hσ₀ W₀ k t ω)

/-- Real-valued rising-edge time expressed as the unit-volatility `driftedBrownian` first-passage
time (`main.tex`, Appendix A.1, lines 716–719). -/
theorem risingEdgeTimeReal_eq_levelPassageTime_driftedBrownian {Ω : Type*} (ϕ₀ f₀ : ℝ) {σ₀ : ℝ}
    (W₀ : ℝ≥0 → Ω → ℝ) (k : ℝ) (hσ₀ : 0 < σ₀) (ω : Ω) :
    risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω =
      (((levelPassageTime (driftedBrownian (f₀ / σ₀) 1 W₀)
        ((k - ϕ₀) / σ₀) ω).untopD 0 : ℝ≥0) : ℝ) := by
  rw [risingEdgeTimeReal_def, risingEdgeTime_eq_levelPassageTime_driftedBrownian ϕ₀ f₀ W₀ k hσ₀]

/-- `risingEdgeTime ϕ₀ f₀ σ₀ W₀ k` is an `ℱ`-stopping time whenever `W₀` is `ℱ`-adapted and has
everywhere-continuous paths. -/
theorem isStoppingTime_risingEdgeTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (ϕ₀ f₀ σ₀ : ℝ) {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : Adapted ℱ W₀) (hcont : ∀ ω, Continuous (W₀ · ω)) (k : ℝ) :
    IsStoppingTime ℱ (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k) :=
  isStoppingTime_levelPassageTime (adapted_oscillatorPhase ϕ₀ f₀ σ₀ hW₀)
    (fun ω ↦ continuous_oscillatorPhase ϕ₀ f₀ σ₀ (hcont ω)) k

/-- Borel measurability of `risingEdgeTime ϕ₀ f₀ σ₀ W₀ k`. -/
@[fun_prop]
theorem measurable_risingEdgeTime {Ω : Type*} [MeasurableSpace Ω] (ϕ₀ f₀ σ₀ : ℝ)
    {W₀ : ℝ≥0 → Ω → ℝ} (hW₀ : ∀ t, Measurable (W₀ t)) (hcont : ∀ ω, Continuous (W₀ · ω)) (k : ℝ) :
    Measurable (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k) :=
  measurable_levelPassageTime (measurable_oscillatorPhase ϕ₀ f₀ σ₀ hW₀)
    (fun ω ↦ continuous_oscillatorPhase ϕ₀ f₀ σ₀ (hcont ω)) k

/-- Borel measurability of `risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k`. -/
@[fun_prop]
theorem measurable_risingEdgeTimeReal {Ω : Type*} [MeasurableSpace Ω] (ϕ₀ f₀ σ₀ : ℝ)
    {W₀ : ℝ≥0 → Ω → ℝ} (hW₀ : ∀ t, Measurable (W₀ t)) (hcont : ∀ ω, Continuous (W₀ · ω)) (k : ℝ) :
    Measurable (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k) :=
  NNReal.continuous_coe.measurable.comp ((measurable_risingEdgeTime ϕ₀ f₀ σ₀ hW₀ hcont k).untopD 0)

/-- Borel measurability of `clockPeriodReal ϕ₀ f₀ σ₀ W₀ k`. -/
@[fun_prop]
theorem measurable_clockPeriodReal {Ω : Type*} [MeasurableSpace Ω] (ϕ₀ f₀ σ₀ : ℝ)
    {W₀ : ℝ≥0 → Ω → ℝ} (hW₀ : ∀ t, Measurable (W₀ t)) (hcont : ∀ ω, Continuous (W₀ · ω)) (k : ℝ) :
    Measurable (clockPeriodReal ϕ₀ f₀ σ₀ W₀ k) :=
  (measurable_risingEdgeTimeReal ϕ₀ f₀ σ₀ hW₀ hcont (k + 1)).sub
    (measurable_risingEdgeTimeReal ϕ₀ f₀ σ₀ hW₀ hcont k)

/-- Monotonicity of rising-edge times in the level threshold on a continuous path (`k₁ ≤ k₂`). -/
theorem risingEdgeTime_mono {Ω : Type*} {ϕ₀ f₀ σ₀ : ℝ} {W₀ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W₀ · ω)) {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) :
    risingEdgeTime ϕ₀ f₀ σ₀ W₀ k₁ ω ≤ risingEdgeTime ϕ₀ f₀ σ₀ W₀ k₂ ω := by
  by_cases htop : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k₂ ω = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨u, hu_eq, _, hu_mem⟩ :=
      isClosed_Ici.exists_hittingAfter_eq (continuous_oscillatorPhase ϕ₀ f₀ σ₀ hcont) htop
    change risingEdgeTime ϕ₀ f₀ σ₀ W₀ k₂ ω = u at hu_eq
    rw [hu_eq]; exact hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ u) (hk.trans hu_mem)

/-- When `k ≤ ϕ₀` and `W₀ 0 ω = 0`, the `k`-th rising edge occurs immediately at `t = 0`. -/
theorem risingEdgeTime_eq_zero_of_le {Ω : Type*} {ϕ₀ f₀ σ₀ k : ℝ} {W₀ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h0 : W₀ 0 ω = 0) (hk : k ≤ ϕ₀) : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω = 0 := by
  refine le_antisymm ?_ bot_le
  have hmem : oscillatorPhase ϕ₀ f₀ σ₀ W₀ 0 ω ∈ Ici k := by
    rw [mem_Ici, oscillatorPhase_zero ϕ₀ f₀ σ₀ h0]; exact hk
  exact hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ 0) hmem

/-- Almost-sure finiteness `P(T_k < ⊤) = 1` of the `k`-th rising-edge time (`0 ≤ f₀`, `0 < σ₀`,
`ϕ₀ ≤ k`). -/
theorem prob_risingEdgeTime_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont : ∀ ω, Continuous (W₀ · ω))
    (h0 : ∀ ω, W₀ 0 ω = 0) {ϕ₀ f₀ σ₀ k : ℝ} (hf₀ : 0 ≤ f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ ≤ k) :
    P {ω | risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω < ⊤} = 1 := by
  have := (hW₀.hasLaw_eval 0).isProbabilityMeasure
  rcases hk.eq_or_lt with rfl | hk_lt
  · have huniv : {ω | risingEdgeTime ϕ₀ f₀ σ₀ W₀ ϕ₀ ω < ⊤} = univ :=
      eq_univ_of_forall fun ω ↦ by
        rw [mem_ofPred_eq, risingEdgeTime_eq_zero_of_le (h0 ω) le_rfl]; exact WithTop.coe_lt_top 0
    rw [huniv, measure_univ]
  · rw [risingEdgeTime_eq_levelPassageTime_driftedBrownian ϕ₀ f₀ W₀ k hσ₀]
    exact hW₀.prob_levelPassageTime_driftedBrownian_lt_top hcont h0
      (div_nonneg hf₀ hσ₀.le) (div_pos (sub_pos.mpr hk_lt) hσ₀)

/-- At a finite rising-edge time `T_k(ω) < ⊤` with `ϕ₀ ≤ k`, `Φ₀(T_k) = k`
(`main.tex`, Eq. (3), line 105). -/
theorem oscillatorPhase_risingEdgeTime_of_lt_top {Ω : Type*} {ϕ₀ f₀ σ₀ k : ℝ}
    {W₀ : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (W₀ · ω)) (h0 : W₀ 0 ω = 0)
    (hk : ϕ₀ ≤ k) (hfin : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω < ⊤) :
    oscillatorPhase ϕ₀ f₀ σ₀ W₀ ((risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0) ω = k :=
  (levelPassageTime_spec_of_lt_top (continuous_oscillatorPhase ϕ₀ f₀ σ₀ hcont)
    ((oscillatorPhase_zero ϕ₀ f₀ σ₀ h0).trans_le hk) hfin).1

/-- Up to a finite rising-edge time `T_k(ω) < ⊤` (`ϕ₀ ≤ k`), the oscillator phase stays `≤ k`. -/
theorem oscillatorPhase_le_of_le_risingEdgeTime {Ω : Type*} {ϕ₀ f₀ σ₀ k : ℝ}
    {W₀ : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (W₀ · ω)) (h0 : W₀ 0 ω = 0)
    (hk : ϕ₀ ≤ k) (hfin : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω < ⊤)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω) :
    oscillatorPhase ϕ₀ f₀ σ₀ W₀ t ω ≤ k :=
  (levelPassageTime_spec_of_lt_top (continuous_oscillatorPhase ϕ₀ f₀ σ₀ hcont)
    ((oscillatorPhase_zero ϕ₀ f₀ σ₀ h0).trans_le hk) hfin).2 t ht

/-- **Theorem 1 Part 1 (`thm:main`, Eq. (5), line 153 & Appendix A.1, lines 720–722)**:
for `0 < f₀`, `0 < σ₀`, and `ϕ₀ < k`, the `k`-th rising-edge time `T_k` has the exact Inverse
Gaussian distribution `IG((k - ϕ₀) / f₀, (k - ϕ₀)² / σ₀²)`. -/
theorem hasLaw_risingEdgeTimeReal_inverseGaussianMeasure {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W₀ : ℝ≥0 → Ω → ℝ} (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P)
    (hcont : ∀ ω, Continuous (W₀ · ω)) (h0 : ∀ ω, W₀ 0 ω = 0)
    {ϕ₀ f₀ σ₀ k : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) :
    HasLaw (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k)
      (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2)) P := by
  rw [funext (risingEdgeTimeReal_eq_levelPassageTime_driftedBrownian ϕ₀ f₀ W₀ k hσ₀)]
  have hlaw := hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure hW₀ hcont h0
    (div_pos hf₀ hσ₀) (div_pos (sub_pos.mpr hk) hσ₀)
  have hmean : (k - ϕ₀) / σ₀ / (f₀ / σ₀) = (k - ϕ₀) / f₀ :=
    div_div_div_cancel_right₀ hσ₀.ne' (k - ϕ₀) f₀
  have hshape : ((k - ϕ₀) / σ₀) ^ 2 = (k - ϕ₀) ^ 2 / σ₀ ^ 2 := div_pow (k - ϕ₀) σ₀ 2
  rwa [hmean, hshape] at hlaw

/-- Pathwise post-`T_k` evolution of the clock oscillator phase (`main.tex`, Appendix A.1,
lines 723–727): at time `s + T_k`, `Φ₀(s + T_k) = k + f₀ s + σ₀ W'_{k, s}` where
`W'_k = shiftedBrownian W₀ T_k`. -/
theorem oscillatorPhase_add_risingEdgeTime_of_lt_top {Ω : Type*}
    {ϕ₀ f₀ σ₀ k : ℝ} {W₀ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W₀ · ω)) (h0 : W₀ 0 ω = 0) (hk : ϕ₀ ≤ k)
    (hfin : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω < ⊤) (s : ℝ≥0) :
    oscillatorPhase ϕ₀ f₀ σ₀ W₀ (s + (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0) ω =
      k + driftedBrownian f₀ σ₀ (shiftedBrownian W₀ (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k)) s ω := by
  have hhit := oscillatorPhase_risingEdgeTime_of_lt_top hcont h0 hk hfin
  simp only [oscillatorPhase_apply, driftedBrownian_apply, shiftedBrownian_apply,
    NNReal.coe_add] at hhit ⊢
  linarith

private lemma withTop_eq_add_coe_of_le_add_iff {a b : WithTop ℝ≥0} {u : ℝ≥0}
    (hge : ∀ t : ℝ≥0, t < u → ¬ a ≤ (t : WithTop ℝ≥0))
    (hiff : ∀ s : ℝ≥0, a ≤ ((s + u : ℝ≥0) : WithTop ℝ≥0) ↔ b ≤ (s : WithTop ℝ≥0)) :
    a = b + (u : WithTop ℝ≥0) := by
  have hua : (u : WithTop ℝ≥0) ≤ a := by
    cases a with
    | top => exact le_top
    | coe t => rw [WithTop.coe_le_coe]; by_contra hlt; exact hge t (not_le.mp hlt) le_rfl
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe s => exact absurd ((hiff s).mpr le_rfl) (WithTop.not_top_le_coe _)
  | coe t =>
    have hut : u ≤ t := WithTop.coe_le_coe.mp hua
    have hsub : t - u + u = t := tsub_add_cancel_of_le hut
    cases b with
    | top =>
      have h1 : ((t : ℝ≥0) : WithTop ℝ≥0) ≤ ((t - u + u : ℝ≥0) : WithTop ℝ≥0) := by rw [hsub]
      exact absurd ((hiff (t - u)).mp h1) (WithTop.not_top_le_coe _)
    | coe s =>
      rw [← WithTop.coe_add, WithTop.coe_inj]
      refine le_antisymm (WithTop.coe_le_coe.mp ((hiff s).mpr le_rfl)) ?_
      have h1 : s ≤ t - u := WithTop.coe_le_coe.mp ((hiff (t - u)).mp (by rw [hsub]))
      exact (add_le_add_left h1 u).trans_eq hsub

/-- **Pathwise additive decomposition of the `(k + 1)`-st rising-edge time** (`main.tex`,
Appendix A.1, lines 723–727): whenever `T_k(ω) < ⊤`, `T_{k+1}(ω)` equals `T_k(ω)` plus the first
passage time of `driftedBrownian (f₀ / σ₀) 1 (shiftedBrownian W₀ T_k)` to level `1 / σ₀`. -/
theorem risingEdgeTime_add_one_eq_add_levelPassageTime_shiftedBrownian {Ω : Type*}
    {ϕ₀ f₀ σ₀ k : ℝ} {W₀ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W₀ · ω)) (h0 : W₀ 0 ω = 0) (hk : ϕ₀ ≤ k) (hσ₀ : 0 < σ₀)
    (hfin : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω < ⊤) :
    risingEdgeTime ϕ₀ f₀ σ₀ W₀ (k + 1) ω =
      levelPassageTime
        (driftedBrownian (f₀ / σ₀) 1 (shiftedBrownian W₀ (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k)))
        (1 / σ₀) ω +
      risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω := by
  have hu_coe : (((risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) =
      risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω := by
    cases h : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω with
    | top => exact False.elim (hfin.ne h)
    | coe u => rfl
  have hΦ_cont : Continuous (oscillatorPhase ϕ₀ f₀ σ₀ W₀ · ω) :=
    continuous_oscillatorPhase ϕ₀ f₀ σ₀ hcont
  have hW'_cont : Continuous (driftedBrownian (f₀ / σ₀) 1
      (shiftedBrownian W₀ (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k)) · ω) :=
    continuous_driftedBrownian (f₀ / σ₀) 1
      ((hcont.comp (continuous_id.add continuous_const)).sub continuous_const)
  have hle_before : ∀ t : ℝ≥0, t ≤ (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0 →
      oscillatorPhase ϕ₀ f₀ σ₀ W₀ t ω ≤ k := fun t htu ↦
    oscillatorPhase_le_of_le_risingEdgeTime hcont h0 hk hfin
      (by rw [← hu_coe]; exact WithTop.coe_le_coe.mpr htu)
  have hshift_iff : ∀ s : ℝ≥0,
      k + 1 ≤ oscillatorPhase ϕ₀ f₀ σ₀ W₀
          (s + (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0) ω ↔
        1 / σ₀ ≤ driftedBrownian (f₀ / σ₀) 1
          (shiftedBrownian W₀ (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k)) s ω := fun s ↦ by
    rw [oscillatorPhase_add_risingEdgeTime_of_lt_top hcont h0 hk hfin s,
      driftedBrownian_apply, driftedBrownian_apply, div_le_iff₀ hσ₀]
    have hmul : (f₀ / σ₀ * (s : ℝ) + 1 *
          shiftedBrownian W₀ (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k) s ω) * σ₀ =
        f₀ * (s : ℝ) + σ₀ * shiftedBrownian W₀ (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k) s ω := by
      field_simp [hσ₀.ne']
    rw [hmul]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← hu_coe]
  refine withTop_eq_add_coe_of_le_add_iff (fun t htu hle ↦ ?_) (fun s ↦ ?_)
  · rw [risingEdgeTime_def, levelPassageTime_def, isClosed_Ici.hittingAfter_le_iff hΦ_cont] at hle
    rcases hle with ⟨v, ⟨_, hvt⟩, hv⟩
    have hvk := hle_before v (hvt.trans htu.le)
    rw [mem_Ici] at hv; linarith
  · rw [risingEdgeTime_def, levelPassageTime_def, isClosed_Ici.hittingAfter_le_iff hΦ_cont,
      levelPassageTime_def, isClosed_Ici.hittingAfter_le_iff hW'_cont]
    constructor
    · rintro ⟨t, ⟨_, htsu⟩, ht⟩
      rw [mem_Ici] at ht
      have hut : (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0 ≤ t := by
        by_contra hlt; have htk := hle_before t (not_le.mp hlt).le; linarith
      refine ⟨t - (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0,
        ⟨bot_le, tsub_le_iff_right.mpr htsu⟩, ?_⟩
      rw [mem_Ici, ← hshift_iff (t - (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0),
        tsub_add_cancel_of_le hut]
      exact ht
    · rintro ⟨r, ⟨_, hrs⟩, hr⟩
      refine ⟨r + (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω).untopD 0,
        ⟨bot_le, add_le_add_left hrs _⟩, ?_⟩
      rw [mem_Ici, hshift_iff r]; exact hr

/-- **Pathwise strong-Markov representation of the clock period `T_{k+1} - T_k`** (`main.tex`,
Appendix A.1, lines 723–727): whenever `T_{k+1}(ω) < ⊤`, `clockPeriodReal ϕ₀ f₀ σ₀ W₀ k ω` equals
the finite-part first-passage time of `driftedBrownian (f₀ / σ₀) 1 (shiftedBrownian W₀ T_k)` to
level `1 / σ₀`. -/
theorem clockPeriodReal_eq_levelPassageTime_shiftedBrownian {Ω : Type*}
    {ϕ₀ f₀ σ₀ k : ℝ} {W₀ : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W₀ · ω)) (h0 : W₀ 0 ω = 0) (hk : ϕ₀ ≤ k) (hσ₀ : 0 < σ₀)
    (hfin1 : risingEdgeTime ϕ₀ f₀ σ₀ W₀ (k + 1) ω < ⊤) :
    clockPeriodReal ϕ₀ f₀ σ₀ W₀ k ω =
      (((levelPassageTime
        (driftedBrownian (f₀ / σ₀) 1 (shiftedBrownian W₀ (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k)))
        (1 / σ₀) ω).untopD 0 : ℝ≥0) : ℝ) := by
  have hfin : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω < ⊤ :=
    (risingEdgeTime_mono hcont (by linarith)).trans_lt hfin1
  have hadd := risingEdgeTime_add_one_eq_add_levelPassageTime_shiftedBrownian
    hcont h0 hk hσ₀ hfin
  rw [clockPeriodReal_def, risingEdgeTimeReal_def, risingEdgeTimeReal_def, hadd]
  cases hτ : risingEdgeTime ϕ₀ f₀ σ₀ W₀ k ω with
  | top => exact False.elim (hfin.ne hτ)
  | coe u =>
    cases hσ : levelPassageTime
        (driftedBrownian (f₀ / σ₀) 1 (shiftedBrownian W₀ (risingEdgeTime ϕ₀ f₀ σ₀ W₀ k)))
        (1 / σ₀) ω with
    | top =>
      rw [hadd, hσ, hτ, WithTop.top_add] at hfin1; exact False.elim (lt_irrefl ⊤ hfin1)
    | coe s =>
      rw [← WithTop.coe_add, WithTop.untopD_coe, WithTop.untopD_coe, WithTop.untopD_coe,
        NNReal.coe_add, add_sub_cancel_right]

/-- **Theorem 1 Part 2 (`thm:main`, Eq. (6), line 158 & Appendix A.1, `eq:clock_cycle`,
lines 723–727)**: for `0 < f₀`, `0 < σ₀`, and `ϕ₀ ≤ k`, the `k`-th clock period `T_{k+1} - T_k` has
the exact Inverse Gaussian distribution `IG(1 / f₀, 1 / σ₀²)`. -/
theorem hasLaw_clockPeriodReal_inverseGaussianMeasure {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W₀ : ℝ≥0 → Ω → ℝ} (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P)
    (hcont : ∀ ω, Continuous (W₀ · ω)) (h0 : ∀ ω, W₀ 0 ω = 0)
    {ϕ₀ f₀ σ₀ k : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ ≤ k) :
    HasLaw (clockPeriodReal ϕ₀ f₀ σ₀ W₀ k)
      (inverseGaussianMeasure (1 / f₀) (1 / σ₀ ^ 2)) P := by
  have := (hW₀.hasLaw_eval 0).isProbabilityMeasure
  let τk := risingEdgeTime ϕ₀ f₀ σ₀ W₀ k
  let W'k := shiftedBrownian W₀ τk
  have hW₀_meas : ∀ t, Measurable (W₀ t) := fun t ↦ (hW₀.adapted t).mono (ℱ.le t) le_rfl
  have hτ_st : IsStoppingTime ℱ τk := isStoppingTime_risingEdgeTime ϕ₀ f₀ σ₀ hW₀.adapted hcont k
  have hτ_meas : Measurable τk := measurable_risingEdgeTime ϕ₀ f₀ σ₀ hW₀_meas hcont k
  have hlt : ∀ᵐ ω ∂P, τk ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt hτ_meas measurable_const)).mpr
      (prob_risingEdgeTime_lt_top hW₀ hcont h0 hf₀.le hσ₀ hk)
  have hτ_fin : ∀ᵐ ω ∂P, τk ω ≠ ⊤ := hlt.mono fun _ h ↦ h.ne
  have hW'_bm : IsBrownianReal W'k P :=
    isBrownianReal_shiftedBrownian hW₀ (Eventually.of_forall hcont) hτ_st hτ_fin
  have hW'_smeas : ∀ t, StronglyMeasurable (W'k t) :=
    fun t ↦ (measurable_shiftedBrownian hW₀_meas hcont hτ_st t).stronglyMeasurable
  have hW'_filt : IsFilteredPreBrownianReal (Filtration.natural W'k hW'_smeas) W'k P :=
    hW'_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hW'_smeas
  have hW'_cont : ∀ ω, Continuous (W'k · ω) := fun ω ↦
    ((hcont ω).comp (continuous_id.add continuous_const)).sub continuous_const
  have hlaw_shift := hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure hW'_filt
    hW'_cont (shiftedBrownian_zero W₀ τk) (div_pos hf₀ hσ₀) (one_div_pos.mpr hσ₀)
  have hmean : 1 / σ₀ / (f₀ / σ₀) = 1 / f₀ := div_div_div_cancel_right₀ hσ₀.ne' 1 f₀
  have hshape : (1 / σ₀) ^ 2 = 1 / σ₀ ^ 2 := div_pow 1 σ₀ 2 |>.trans (by rw [one_pow])
  rw [hmean, hshape] at hlaw_shift
  have hτ1_meas : Measurable (risingEdgeTime ϕ₀ f₀ σ₀ W₀ (k + 1)) :=
    measurable_risingEdgeTime ϕ₀ f₀ σ₀ hW₀_meas hcont (k + 1)
  have hτ1_fin : ∀ᵐ ω ∂P, risingEdgeTime ϕ₀ f₀ σ₀ W₀ (k + 1) ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt hτ1_meas measurable_const)).mpr
      (prob_risingEdgeTime_lt_top hW₀ hcont h0 hf₀.le hσ₀ (by linarith))
  refine hlaw_shift.congr ?_
  filter_upwards [hτ1_fin] with ω hω
  exact clockPeriodReal_eq_levelPassageTime_shiftedBrownian (hcont ω) (h0 ω) hk hσ₀ hω

/-- **Theorem 1 Part 3 (`thm:main`, Eqs. (4)–(5), lines 146–155 & Appendix A.1, line 729)**:
for `0 < f₀`, `0 < σ₀`, `ϕ₀ < k`, and `N ~ N(0, 1)` independent of `T_k`, the sampled phase
`ϕ₁ + f₁ T_k + σ₁ √T_k N` has law `sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k`. -/
theorem hasLaw_sampledPhase_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont : ∀ ω, Continuous (W₀ · ω))
    (h0 : ∀ ω, W₀ 0 ω = 0) {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀)
    (ϕ₁ f₁ σ₁ : ℝ) {k : ℝ} (hk : ϕ₀ < k) {N : Ω → ℝ}
    (hN : HasLaw N (gaussianReal 0 1) P)
    (hind : IndepFun (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k) N P) :
    HasLaw (fun ω ↦ ϕ₁ + f₁ * risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω +
        σ₁ * √(risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω) * N ω)
      (sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) P :=
  hasLaw_normalVarianceMeanMixture_of_indepFun ϕ₁ f₁ σ₁
    (hasLaw_risingEdgeTimeReal_inverseGaussianMeasure hW₀ hcont h0 hf₀ hσ₀ hk)
    ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le) hN hind

/-- **Theorem 1 Part 4 (`thm:main`, Eq. (7), line 162 & Appendix A.1, lines 731–734)**:
for `0 < f₀`, `0 < σ₀`, `ϕ₀ ≤ k`, and `N ~ N(0, 1)` independent of `Z = T_{k+1} - T_k`, the
one-cycle phase increment `f₁ Z + σ₁ √Z N` has the variance-mean mixture law
`phaseIncrementLaw f₀ σ₀ f₁ σ₁`. -/
theorem hasLaw_phaseIncrement_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont : ∀ ω, Continuous (W₀ · ω))
    (h0 : ∀ ω, W₀ 0 ω = 0) {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀)
    (f₁ σ₁ : ℝ) {k : ℝ} (hk : ϕ₀ ≤ k) {N : Ω → ℝ}
    (hN : HasLaw N (gaussianReal 0 1) P)
    (hind : IndepFun (clockPeriodReal ϕ₀ f₀ σ₀ W₀ k) N P) :
    HasLaw (fun ω ↦ f₁ * clockPeriodReal ϕ₀ f₀ σ₀ W₀ k ω +
        σ₁ * √(clockPeriodReal ϕ₀ f₀ σ₀ W₀ k ω) * N ω)
      (phaseIncrementLaw f₀ σ₀ f₁ σ₁) P := by
  rw [phaseIncrementLaw_def]
  simpa only [zero_add] using
    hasLaw_normalVarianceMeanMixture_of_indepFun 0 f₁ σ₁
      (hasLaw_clockPeriodReal_inverseGaussianMeasure hW₀ hcont h0 hf₀ hσ₀ hk)
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le) hN hind

/-- **Theorem 1 Part 4, NIG form (`thm:main`, Eq. (8), lines 165–172 & Appendix A.1, line 746)**:
for `0 < f₀`, `0 < σ₀`, `0 < f₁`, `0 < σ₁`, `ϕ₀ ≤ k`, and `N ~ N(0, 1)` independent of
`Z = T_{k+1} - T_k`, the one-cycle phase increment `f₁ Z + σ₁ √Z N` has the Normal-Inverse
Gaussian law `nigMeasure (nigAlpha f₀ σ₀ f₁ σ₁) (nigBeta f₁ σ₁) 0 (nigDelta σ₀ σ₁)`. -/
theorem hasLaw_phaseIncrement_nigMeasure_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont : ∀ ω, Continuous (W₀ · ω))
    (h0 : ∀ ω, W₀ 0 ω = 0) {ϕ₀ f₀ σ₀ f₁ σ₁ : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hf₁ : 0 < f₁) (hσ₁ : 0 < σ₁)
    {k : ℝ} (hk : ϕ₀ ≤ k) {N : Ω → ℝ}
    (hN : HasLaw N (gaussianReal 0 1) P)
    (hind : IndepFun (clockPeriodReal ϕ₀ f₀ σ₀ W₀ k) N P) :
    HasLaw (fun ω ↦ f₁ * clockPeriodReal ϕ₀ f₀ σ₀ W₀ k ω +
        σ₁ * √(clockPeriodReal ϕ₀ f₀ σ₀ W₀ k ω) * N ω)
      (nigMeasure (nigAlpha f₀ σ₀ f₁ σ₁) (nigBeta f₁ σ₁) 0 (nigDelta σ₀ σ₁)) P := by
  rw [← phaseIncrementLaw_eq_nigMeasure hf₀ hσ₀ hf₁ hσ₁]
  exact hasLaw_phaseIncrement_of_indepFun hW₀ hcont h0 hf₀ hσ₀ f₁ σ₁ hk hN hind

/-! ### Section 3: Corollary 1 & Appendix A.2 — Exact Means and Variances -/

/-- Expected `k`-th rising-edge time `E[T_k] = (k - ϕ₀) / f₀` (`main.tex`, Corollary 1 &
Appendix A.2, lines 180, 779–781). -/
theorem integral_risingEdgeTimeReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont : ∀ ω, Continuous (W₀ · ω))
    (h0 : ∀ ω, W₀ 0 ω = 0) {ϕ₀ f₀ σ₀ k : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) :
    ∫ ω, risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k ω ∂P = (k - ϕ₀) / f₀ :=
  integral_of_hasLaw_inverseGaussianMeasure (div_pos (sub_pos.mpr hk) hf₀)
    (div_pos (sq_pos_of_pos (sub_pos.mpr hk)) (sq_pos_of_pos hσ₀))
    (hasLaw_risingEdgeTimeReal_inverseGaussianMeasure hW₀ hcont h0 hf₀ hσ₀ hk)

/-- Variance of the `k`-th rising-edge time `Var[T_k] = (k - ϕ₀) σ₀² / f₀³` (`main.tex`,
Corollary 1 & Appendix A.2, lines 181, 779–781). -/
theorem variance_risingEdgeTimeReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont : ∀ ω, Continuous (W₀ · ω))
    (h0 : ∀ ω, W₀ 0 ω = 0) {ϕ₀ f₀ σ₀ k : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) :
    variance (risingEdgeTimeReal ϕ₀ f₀ σ₀ W₀ k) P = (k - ϕ₀) * σ₀ ^ 2 / f₀ ^ 3 := by
  have hsub : 0 < k - ϕ₀ := sub_pos.mpr hk
  rw [variance_of_hasLaw_inverseGaussianMeasure (div_pos hsub hf₀)
    (div_pos (sq_pos_of_pos hsub) (sq_pos_of_pos hσ₀))
    (hasLaw_risingEdgeTimeReal_inverseGaussianMeasure hW₀ hcont h0 hf₀ hσ₀ hk)]
  field_simp [hsub.ne', hf₀.ne', hσ₀.ne']

/-- Expected `k`-th clock period `E[T_{k+1} - T_k] = 1 / f₀` (`main.tex`, Corollary 2 &
Example 1, lines 188–195). -/
theorem integral_clockPeriodReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont : ∀ ω, Continuous (W₀ · ω))
    (h0 : ∀ ω, W₀ 0 ω = 0) {ϕ₀ f₀ σ₀ k : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ ≤ k) :
    ∫ ω, clockPeriodReal ϕ₀ f₀ σ₀ W₀ k ω ∂P = 1 / f₀ :=
  integral_of_hasLaw_inverseGaussianMeasure (one_div_pos.mpr hf₀)
    (one_div_pos.mpr (sq_pos_of_pos hσ₀))
    (hasLaw_clockPeriodReal_inverseGaussianMeasure hW₀ hcont h0 hf₀ hσ₀ hk)

/-- Variance of the `k`-th clock period `Var[T_{k+1} - T_k] = σ₀² / f₀³` (`main.tex`,
Corollary 2 & Appendix A.2, lines 188–191, 780–781). -/
theorem variance_clockPeriodReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W₀ : ℝ≥0 → Ω → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont : ∀ ω, Continuous (W₀ · ω))
    (h0 : ∀ ω, W₀ 0 ω = 0) {ϕ₀ f₀ σ₀ k : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ ≤ k) :
    variance (clockPeriodReal ϕ₀ f₀ σ₀ W₀ k) P = σ₀ ^ 2 / f₀ ^ 3 := by
  rw [variance_of_hasLaw_inverseGaussianMeasure (one_div_pos.mpr hf₀)
    (one_div_pos.mpr (sq_pos_of_pos hσ₀))
    (hasLaw_clockPeriodReal_inverseGaussianMeasure hW₀ hcont h0 hf₀ hσ₀ hk)]
  field_simp [hf₀.ne', hσ₀.ne']

/-- **Corollary 1 mean decomposition (`cor:mean_variance`, first equality of line 180)**:
`E[Φ₁(T_k)] = ϕ₁ + f₁ E[T_k]`. -/
theorem integral_id_sampledPhaseLaw_eq_add_mul_integral (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ)
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) :
    ∫ x, x ∂sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k =
      ϕ₁ + f₁ * ∫ t, t ∂inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2) := by
  have hsub : 0 < k - ϕ₀ := sub_pos.mpr hk
  have : IsProbabilityMeasure
      (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2)) :=
    isProbabilityMeasure_inverseGaussianMeasure (div_pos hsub hf₀)
      (div_pos (sq_pos_of_pos hsub) (sq_pos_of_pos hσ₀))
  exact integral_id_normalVarianceMeanMixture ϕ₁ f₁ σ₁
    ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le)
    (memLp_id_inverseGaussianMeasure _ _ 2)

/-- **Corollary 1 closed-form mean (`cor:mean_variance`, second equality of line 180)**:
`E[Φ₁(T_k)] = ϕ₁ + (k - ϕ₀) * (f₁ / f₀)`. -/
theorem integral_id_sampledPhaseLaw (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ)
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) :
    ∫ x, x ∂sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k = ϕ₁ + (k - ϕ₀) * (f₁ / f₀) := by
  have hsub : 0 < k - ϕ₀ := sub_pos.mpr hk
  rw [integral_id_sampledPhaseLaw_eq_add_mul_integral ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k hf₀ hσ₀ hk,
    integral_id_inverseGaussianMeasure (div_pos hsub hf₀)
      (div_pos (sq_pos_of_pos hsub) (sq_pos_of_pos hσ₀))]; ring

/-- **Corollary 1 variance decomposition (`cor:mean_variance`, first equality of line 181)**:
`Var[Φ₁(T_k)] = f₁² Var[T_k] + σ₁² E[T_k]`. -/
theorem variance_id_sampledPhaseLaw_eq_add (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ)
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) :
    variance id (sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) =
      f₁ ^ 2 * variance id (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2)) +
        σ₁ ^ 2 * ∫ t, t ∂inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2) := by
  have hsub : 0 < k - ϕ₀ := sub_pos.mpr hk
  have : IsProbabilityMeasure
      (inverseGaussianMeasure ((k - ϕ₀) / f₀) ((k - ϕ₀) ^ 2 / σ₀ ^ 2)) :=
    isProbabilityMeasure_inverseGaussianMeasure (div_pos hsub hf₀)
      (div_pos (sq_pos_of_pos hsub) (sq_pos_of_pos hσ₀))
  exact variance_id_normalVarianceMeanMixture ϕ₁ f₁ σ₁
    ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le)
    (memLp_id_inverseGaussianMeasure _ _ 2)

/-- **Corollary 1 closed-form variance (`cor:mean_variance`, second equality of line 181)**:
`Var[Φ₁(T_k)] = (f₁² / f₀³) (k - ϕ₀) σ₀² + (k - ϕ₀) (σ₁² / f₀)`. -/
theorem variance_id_sampledPhaseLaw (ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ)
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ < k) :
    variance id (sampledPhaseLaw ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k) =
      (f₁ ^ 2 / f₀ ^ 3) * (k - ϕ₀) * σ₀ ^ 2 + (k - ϕ₀) * (σ₁ ^ 2 / f₀) := by
  have hsub : 0 < k - ϕ₀ := sub_pos.mpr hk
  have hμ : 0 < (k - ϕ₀) / f₀ := div_pos hsub hf₀
  have hlam : 0 < (k - ϕ₀) ^ 2 / σ₀ ^ 2 := div_pos (sq_pos_of_pos hsub) (sq_pos_of_pos hσ₀)
  rw [variance_id_sampledPhaseLaw_eq_add ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k hf₀ hσ₀ hk,
    variance_id_inverseGaussianMeasure hμ hlam, integral_id_inverseGaussianMeasure hμ hlam]
  field_simp [hsub.ne', hf₀.ne', hσ₀.ne']

/-- Expected one-cycle phase increment `E[Φ₁(T_{k+1}) - Φ₁(T_k)] = f₁ / f₀`
(`main.tex`, Corollary 1 & Section 2.3, lines 180, 206). -/
theorem integral_id_phaseIncrementLaw {f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (f₁ σ₁ : ℝ) :
    ∫ x, x ∂phaseIncrementLaw f₀ σ₀ f₁ σ₁ = f₁ / f₀ := by
  have hμ : 0 < 1 / f₀ := one_div_pos.mpr hf₀
  have hlam : 0 < 1 / σ₀ ^ 2 := one_div_pos.mpr (sq_pos_of_pos hσ₀)
  have : IsProbabilityMeasure (inverseGaussianMeasure (1 / f₀) (1 / σ₀ ^ 2)) :=
    isProbabilityMeasure_inverseGaussianMeasure hμ hlam
  rw [phaseIncrementLaw_def, integral_id_normalVarianceMeanMixture 0 f₁ σ₁
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le)
      (memLp_id_inverseGaussianMeasure _ _ 2), integral_id_inverseGaussianMeasure hμ hlam]; ring

/-- Variance of the one-cycle phase increment
`Var[Φ₁(T_{k+1}) - Φ₁(T_k)] = (f₁² / f₀³) σ₀² + σ₁² / f₀`
(`main.tex`, Corollary 1 & Section 2.3, lines 181, 206). -/
theorem variance_id_phaseIncrementLaw {f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (f₁ σ₁ : ℝ) :
    variance id (phaseIncrementLaw f₀ σ₀ f₁ σ₁) =
      (f₁ ^ 2 / f₀ ^ 3) * σ₀ ^ 2 + σ₁ ^ 2 / f₀ := by
  have hμ : 0 < 1 / f₀ := one_div_pos.mpr hf₀
  have hlam : 0 < 1 / σ₀ ^ 2 := one_div_pos.mpr (sq_pos_of_pos hσ₀)
  have : IsProbabilityMeasure (inverseGaussianMeasure (1 / f₀) (1 / σ₀ ^ 2)) :=
    isProbabilityMeasure_inverseGaussianMeasure hμ hlam
  rw [phaseIncrementLaw_def, variance_id_normalVarianceMeanMixture 0 f₁ σ₁
      ((ae_pos_inverseGaussianMeasure _ _).mono fun _ hv ↦ hv.le)
      (memLp_id_inverseGaussianMeasure _ _ 2),
    variance_id_inverseGaussianMeasure hμ hlam, integral_id_inverseGaussianMeasure hμ hlam]
  field_simp [hf₀.ne', hσ₀.ne']

/-! ### Section 4: Corollary 2, Example 1, and Domain-Authentic Wiener-Space Witness -/

/-- **Corollary 2 (`cor:relating_jitters`, Eq. (10), lines 187–192), measure form**:
for `T ~ IG(1 / f, 1 / σ²)` (`0 < f`, `0 < σ`), `Var[T] / E[T]² = σ² / f`. -/
theorem variance_div_sq_integral_inverseGaussian_clockPeriod {f σ : ℝ}
    (hf : 0 < f) (hσ : 0 < σ) :
    variance id (inverseGaussianMeasure (1 / f) (1 / σ ^ 2)) /
      (∫ t, t ∂inverseGaussianMeasure (1 / f) (1 / σ ^ 2)) ^ 2 = σ ^ 2 / f := by
  have hμ : 0 < 1 / f := one_div_pos.mpr hf
  have hlam : 0 < 1 / σ ^ 2 := one_div_pos.mpr (sq_pos_of_pos hσ)
  rw [variance_id_inverseGaussianMeasure hμ hlam, integral_id_inverseGaussianMeasure hμ hlam]
  field_simp [hf.ne', hσ.ne']

/-- **Corollary 2 (`cor:relating_jitters`, Eq. (10), lines 187–192), stochastic clock-period form**:
for `T = T_{k+1} - T_k` (`0 < f₀`, `0 < σ₀`, `ϕ₀ ≤ k`), `Var[T] / E[T]² = σ₀² / f₀`. -/
theorem variance_div_sq_integral_clockPeriodReal {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W₀ : ℝ≥0 → Ω → ℝ} (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P)
    (hcont : ∀ ω, Continuous (W₀ · ω)) (h0 : ∀ ω, W₀ 0 ω = 0)
    {ϕ₀ f₀ σ₀ k : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk : ϕ₀ ≤ k) :
    variance (clockPeriodReal ϕ₀ f₀ σ₀ W₀ k) P /
      (∫ ω, clockPeriodReal ϕ₀ f₀ σ₀ W₀ k ω ∂P) ^ 2 = σ₀ ^ 2 / f₀ := by
  rw [variance_clockPeriodReal hW₀ hcont h0 hf₀ hσ₀ hk,
    integral_clockPeriodReal hW₀ hcont h0 hf₀ hσ₀ hk]
  field_simp [hf₀.ne', hσ₀.ne']

/-- **Example 1 phase-variance relation (`main.tex`, lines 193–197)**:
for a sampled oscillator `O₁` with cycle duration `T ~ IG(1 / f₁, 1 / σ₁²)` (`0 < f₁`, `0 < σ₁`)
and a jitter-free reference clock of frequency `f₀`, the one-cycle phase variance increase
`Q = σ₁² / f₀` equals `(Var[T] / E[T]²) * (f₁ / f₀)`. -/
theorem example1_phase_variance_increase {f₀ f₁ σ₁ : ℝ}
    (hf₁ : 0 < f₁) (hσ₁ : 0 < σ₁) :
    σ₁ ^ 2 / f₀ =
      (variance id (inverseGaussianMeasure (1 / f₁) (1 / σ₁ ^ 2)) /
        (∫ t, t ∂inverseGaussianMeasure (1 / f₁) (1 / σ₁ ^ 2)) ^ 2) * (f₁ / f₀) := by
  rw [variance_div_sq_integral_inverseGaussian_clockPeriod hf₁ hσ₁, div_mul_div_cancel₀ hf₁.ne']

/-- **Domain-authentic Wiener-space witness for Theorem 1 and Corollaries 1–2** on
`levyCiesielskiStdMeasure` with `gluedWienerProcess` at the Figure 1 oscillator parameters
`ϕ₀ = 0, f₀ = 5, σ₀ = 1 / 50 = 0.02, ϕ₁ = 0, f₁ = 7, σ₁ = 1 / 50 = 0.02, k = 1`
(`main.tex`, Figure 1 caption, line 115). -/
theorem exists_wiener_oscillator_risingEdge_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      levyCiesielskiStdMeasure
        {ω | risingEdgeTime 0 5 (1 / 50) gluedWienerProcess 1 ω < ⊤} = 1 ∧
      HasLaw (risingEdgeTimeReal 0 5 (1 / 50) gluedWienerProcess 1)
        (inverseGaussianMeasure (1 / 5) 2500) levyCiesielskiStdMeasure ∧
      HasLaw (clockPeriodReal 0 5 (1 / 50) gluedWienerProcess 1)
        (inverseGaussianMeasure (1 / 5) 2500) levyCiesielskiStdMeasure ∧
      (∫ ω, risingEdgeTimeReal 0 5 (1 / 50) gluedWienerProcess 1 ω
        ∂levyCiesielskiStdMeasure) = 1 / 5 ∧
      variance (clockPeriodReal 0 5 (1 / 50) gluedWienerProcess 1) levyCiesielskiStdMeasure /
        (∫ ω, clockPeriodReal 0 5 (1 / 50) gluedWienerProcess 1 ω
          ∂levyCiesielskiStdMeasure) ^ 2 = 1 / 12500 ∧
      (∫ x, x ∂sampledPhaseLaw 0 5 (1 / 50) 0 7 (1 / 50) 1) = 7 / 5 ∧
      phaseIncrementLaw 5 (1 / 50) 7 (1 / 50) =
        nigMeasure (nigAlpha 5 (1 / 50) 7 (1 / 50)) (nigBeta 7 (1 / 50)) 0
          (nigDelta (1 / 50) (1 / 50)) := by
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hfilt :=
    isPreBrownianReal_gluedWienerProcess_levyCiesielski.isFilteredPreBrownianReal_natural hmeas
  have hcont := continuous_gluedWienerProcess
  have h0 := gluedWienerProcess_zero
  have hf₀ : (0 : ℝ) < 5 := by norm_num
  have hσ₀ : (0 : ℝ) < 1 / 50 := by norm_num
  have hf₁ : (0 : ℝ) < 7 := by norm_num
  have hk : (0 : ℝ) < 1 := by norm_num
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact prob_risingEdgeTime_lt_top hfilt hcont h0 hf₀.le hσ₀ hk.le
  · have hlaw := hasLaw_risingEdgeTimeReal_inverseGaussianMeasure hfilt hcont h0 hf₀ hσ₀ hk
    rw [show ((1 : ℝ) - 0) / 5 = 1 / 5 by norm_num,
      show ((1 : ℝ) - 0) ^ 2 / (1 / 50) ^ 2 = 2500 by norm_num] at hlaw
    exact hlaw
  · have hlaw := hasLaw_clockPeriodReal_inverseGaussianMeasure hfilt hcont h0 hf₀ hσ₀ hk.le
    rw [show (1 : ℝ) / (1 / 50) ^ 2 = 2500 by norm_num] at hlaw
    exact hlaw
  · rw [integral_risingEdgeTimeReal hfilt hcont h0 hf₀ hσ₀ hk]; norm_num
  · rw [variance_div_sq_integral_clockPeriodReal hfilt hcont h0 hf₀ hσ₀ hk.le]; norm_num
  · rw [integral_id_sampledPhaseLaw 0 5 (1 / 50) 0 7 (1 / 50) 1 hf₀ hσ₀ hk]; norm_num
  · exact phaseIncrementLaw_eq_nigMeasure hf₀ hσ₀ hf₁ hσ₀

end Papers.arxiv_2410_08259

end
