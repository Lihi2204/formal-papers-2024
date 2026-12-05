module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sridhar B Mudhangulla, Naveen K Rajarajan, Olugbenga Moses Anubi (Naveen Kumar Rajarajan,
Sridhar Babu Mudhangulla, Olugbenga Moses Anubi), "Passive Stability and Adaptive Control of
Teleoperated System using Wave Variables and Predictor Techniques", arXiv:2408.07878 (2024;
version tag unspecified in staged source), https://arxiv.org/abs/2408.07878. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_07878.Defs
public import Papers.arxiv_2408_07878.Predictors

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Passivity Interconnections, Delay Instability, and Wave-Variable Stability (`arXiv:2408.07878`)

This module formalizes the integral energy bounds, Lyapunov storage monotonicity, passive
interconnection laws, wave-power equivalence, time-delayed power-variable non-passivity,
time-delayed wave-variable lossless passivity, impedance-matched termination energy identities, and
predictor-coupled wave equations from Sections 3.1, 3.2, and 4 of Mudhangulla, Rajarajan, and Anubi
(`arXiv:2408.07878`).

## Main declarations

- **Integral energy balance, Lyapunov stability, and passive interconnections (Section 3.1)**:
  - `Papers.arxiv_2408_07878.integral_power_eq_sub_add_integral_dissipation`,
    `Papers.arxiv_2408_07878.integral_power_ge_sub_storage`,
    `Papers.arxiv_2408_07878.integral_power_eq_sub_storage_of_lossless`.
  - `Papers.arxiv_2408_07878.IsPassiveOn.antitoneOn_storage_of_nonpos_power`,
    `Papers.arxiv_2408_07878.IsStrictlyPassiveOn.strictAntiOn_storage_of_nonpos_power`.
  - `Papers.arxiv_2408_07878.IsPassiveOn.parallel`,
    `Papers.arxiv_2408_07878.IsPassiveOn.negativeFeedback`,
    `Papers.arxiv_2408_07878.IsTwoPortPassiveOn.cascade`.
- **Two-port wave power equivalence and wave passivity bound (Section 3.2)**:
  - `Papers.arxiv_2408_07878.twoPortPower_eq_wavePower`,
    `Papers.arxiv_2408_07878.twoPortPower_eq_wavePower_of_symm`,
    `Papers.arxiv_2408_07878.integral_outputWave_le_integral_inputWave`.
- **Delayed power-variable decomposition and non-passivity
  (Section 4, `\label{eq_5}`–`\label{eq_7}`)**:
  - `Papers.arxiv_2408_07878.twoPortPower_eq_expanded_sq`,
    `Papers.arxiv_2408_07878.delayedPowerStorage`,
    `Papers.arxiv_2408_07878.delayedPowerStorage_def`,
    `Papers.arxiv_2408_07878.delayedPowerDissipation`,
    `Papers.arxiv_2408_07878.hasDerivAt_delayedPowerStorage`,
    `Papers.arxiv_2408_07878.twoPortPower_delayed_decomposition`,
    `Papers.arxiv_2408_07878.exists_delayedPowerDissipation_neg`,
    `Papers.arxiv_2408_07878.not_isTwoPortPassiveOn_delayed_power`.
- **Delayed wave-variable lossless passivity (Section 4, lines 221–230)**:
  - `Papers.arxiv_2408_07878.delayedWaveStorage`,
    `Papers.arxiv_2408_07878.delayedWaveStorage_def`,
    `Papers.arxiv_2408_07878.delayedWaveStorage_nonneg`,
    `Papers.arxiv_2408_07878.hasDerivAt_delayedWaveStorage`,
    `Papers.arxiv_2408_07878.wavePower_eq_deriv_delayedWaveStorage`,
    `Papers.arxiv_2408_07878.isTwoPortLosslessOn_delayed_wave`,
    `Papers.arxiv_2408_07878.integral_delayedWave_passivity_bound`.
- **Impedance-matched termination and predictor-coupled wave equations
  (Section 4, `\label{eq_8}`–`\label{eq_10}`)**:
  - `Papers.arxiv_2408_07878.operatorTermination_dissipation_identity`,
    `Papers.arxiv_2408_07878.remoteTermination_power_identity`,
    `Papers.arxiv_2408_07878.smithPredictedOperatorWave`,
    `Papers.arxiv_2408_07878.smithPredictedOperatorFeedback`,
    `Papers.arxiv_2408_07878.smithPredictedOperatorFeedback_eq_of_exact_model`,
    `Papers.arxiv_2408_07878.mjPredictedRemoteWave`,
    `Papers.arxiv_2408_07878.mjPredictedRemoteCommand`,
    `Papers.arxiv_2408_07878.mjPredictedRemoteCommand_eq_of_exact`.

## Source correspondence

- `main.tex` (`arXiv:2408.07878`, version tag unspecified in staged
  source):
  - Section 3.1 (`\label{eq_1}`, lines 68–83): integral energy balance, Lyapunov monotonicity, and
    parallel, negative-feedback, and two-port cascade passivity composition theorems.
  - Section 3.2 (`\label{eq_2}`–`\label{eq_4}`, lines 86–152): general two-port power / wave power
    equivalence and wave passivity integral inequality.
  - Section 4 (`\label{eq_5}`, lines 191–218): delayed power
    transmission decomposition and non-passivity counterexample.
  - Section 4 (lines 221–230): lossless two-port passivity of delayed wave transmission for
    arbitrary constant delay `τ ≥ 0`.
  - Section 4 (`\label{eq_8}`, lines 231–273): impedance-matched
    termination identities and Smith/MJ predictor wave equations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_07878

open MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Integral Energy Balance, Lyapunov Stability, and Passive Interconnections -/

section PassivityCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integral energy balance for a passive one-port system on `[t₀, t]` (`t₀ ≤ t`):
`∫ s in t₀..t, ⟪x s, y s⟫_ℝ = E_stor t - E_stor t₀ + ∫ s in t₀..t, ζ s`. -/
theorem integral_power_eq_sub_add_integral_dissipation
    {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ t : ℝ}
    (hp : IsPassiveOn x y E_stor ζ t₀) (ht : t₀ ≤ t)
    (hpow_cont : ContinuousOn (fun s ↦ ⟪x s, y s⟫_ℝ) (Set.Icc t₀ t))
    (hζ_cont : ContinuousOn ζ (Set.Icc t₀ t)) :
    (∫ s in t₀..t, ⟪x s, y s⟫_ℝ) = E_stor t - E_stor t₀ + ∫ s in t₀..t, ζ s := by
  have hE_cont : ContinuousOn E_stor (Set.Icc t₀ t) :=
    hp.continuousOn.mono Set.Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Set.Ioo t₀ t, HasDerivAt E_stor (⟪x s, y s⟫_ℝ - ζ s) s := fun s hs ↦
    (hp.hasDerivWithinAt hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have hint_pow : IntervalIntegrable (fun s ↦ ⟪x s, y s⟫_ℝ) volume t₀ t :=
    hpow_cont.intervalIntegrable_of_Icc ht
  have hint_ζ : IntervalIntegrable ζ volume t₀ t :=
    hζ_cont.intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hE_cont hderiv
    (hint_pow.sub hint_ζ)
  rw [intervalIntegral.integral_sub hint_pow hint_ζ] at hftc
  linarith

/-- Integral energy supply inequality for a passive one-port system on `[t₀, t]` (`t₀ ≤ t`):
the net energy supplied on `[t₀, t]` is at least `E_stor t - E_stor t₀`. -/
theorem integral_power_ge_sub_storage
    {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ t : ℝ}
    (hp : IsPassiveOn x y E_stor ζ t₀) (ht : t₀ ≤ t)
    (hpow_cont : ContinuousOn (fun s ↦ ⟪x s, y s⟫_ℝ) (Set.Icc t₀ t))
    (hζ_cont : ContinuousOn ζ (Set.Icc t₀ t)) :
    E_stor t - E_stor t₀ ≤ ∫ s in t₀..t, ⟪x s, y s⟫_ℝ := by
  have hbal := integral_power_eq_sub_add_integral_dissipation hp ht hpow_cont hζ_cont
  have hnonneg : 0 ≤ ∫ s in t₀..t, ζ s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ hp.dissipation_nonneg hs.1
  linarith

/-- Integral energy conservation for a lossless one-port system on `[t₀, t]` (`t₀ ≤ t`):
`∫ s in t₀..t, ⟪x s, y s⟫_ℝ = E_stor t - E_stor t₀`. -/
theorem integral_power_eq_sub_storage_of_lossless
    {x y : ℝ → E} {E_stor : ℝ → ℝ} {t₀ t : ℝ}
    (hl : IsLosslessOn x y E_stor t₀) (ht : t₀ ≤ t)
    (hpow_cont : ContinuousOn (fun s ↦ ⟪x s, y s⟫_ℝ) (Set.Icc t₀ t)) :
    (∫ s in t₀..t, ⟪x s, y s⟫_ℝ) = E_stor t - E_stor t₀ := by
  have hbal := integral_power_eq_sub_add_integral_dissipation hl.isPassiveOn ht hpow_cont
    continuousOn_const
  simpa using hbal

/-- Lyapunov storage monotonicity: when a passive system receives non-positive external power
(`⟪x s, y s⟫_ℝ ≤ 0` for all `s ≥ t₀`, in particular when `x = 0` or `y = 0`), its stored energy
`E_stor` is antitone on `[t₀, ∞)`. -/
theorem IsPassiveOn.antitoneOn_storage_of_nonpos_power
    {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ : ℝ}
    (hp : IsPassiveOn x y E_stor ζ t₀) (hpow : ∀ s ≥ t₀, ⟪x s, y s⟫_ℝ ≤ 0) :
    AntitoneOn E_stor (Set.Ici t₀) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) hp.continuousOn ?_ ?_
  · intro s hs
    rw [interior_Ici] at hs
    exact ((hp.hasDerivWithinAt hs.le).hasDerivAt
      (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hd := ((hp.hasDerivWithinAt hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv
    have hζ := hp.dissipation_nonneg hs.le
    have hp_le := hpow s hs.le
    linarith

/-- Strict Lyapunov storage decrease: for a strictly passive system with threshold `E_min` and
non-positive external power (`⟪x s, y s⟫_ℝ ≤ 0` for all `s ≥ t₀`), if `t₀ ≤ t₁ < t₂` and
`E_min < E_stor t₂`, then `E_stor t₂ < E_stor t₁`. -/
theorem IsStrictlyPassiveOn.strictAntiOn_storage_of_nonpos_power
    {x y : ℝ → E} {E_stor ζ : ℝ → ℝ} {E_min t₀ t₁ t₂ : ℝ}
    (hsp : IsStrictlyPassiveOn x y E_stor ζ E_min t₀) (hpow : ∀ s ≥ t₀, ⟪x s, y s⟫_ℝ ≤ 0)
    (ht₁ : t₀ ≤ t₁) (ht₁₂ : t₁ < t₂) (hgt : E_min < E_stor t₂) :
    E_stor t₂ < E_stor t₁ := by
  have hant := hsp.isPassiveOn.antitoneOn_storage_of_nonpos_power hpow
  have hsanti : StrictAntiOn E_stor (Set.Icc t₁ t₂) :=
    strictAntiOn_of_deriv_neg (convex_Icc t₁ t₂)
      (hsp.continuousOn.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht₁)))
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hs0 : t₀ ≤ s := ht₁.trans hs.1.le
        have hEs : E_min < E_stor s := lt_of_lt_of_le hgt (hant hs0 (ht₁.trans ht₁₂.le) hs.2.le)
        have hd := ((hsp.hasDerivWithinAt hs0).hasDerivAt (Ici_mem_nhds (ht₁.trans_lt hs.1))).deriv
        have hζ := hsp.dissipation_pos hs0 hEs
        have hp_le := hpow s hs0
        linarith)
  exact hsanti (left_mem_Icc.mpr ht₁₂.le) (right_mem_Icc.mpr ht₁₂.le) ht₁₂

private lemma bddBelow_add_fun {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BddBelow (f '' s)) (hg : BddBelow (g '' s)) :
    BddBelow ((fun t ↦ f t + g t) '' s) := by
  rcases hf with ⟨a, ha⟩
  rcases hg with ⟨b, hb⟩
  refine ⟨a + b, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact add_le_add (ha ⟨t, ht, rfl⟩) (hb ⟨t, ht, rfl⟩)

/-- Parallel interconnection of two passive one-port systems sharing input `x` with summed output
`y₁ + y₂` is passive with stored energy `E₁ + E₂` and dissipation rate `ζ₁ + ζ₂`. -/
theorem IsPassiveOn.parallel
    {x y₁ y₂ : ℝ → E} {E₁ E₂ ζ₁ ζ₂ : ℝ → ℝ} {t₀ : ℝ}
    (h₁ : IsPassiveOn x y₁ E₁ ζ₁ t₀) (h₂ : IsPassiveOn x y₂ E₂ ζ₂ t₀) :
    IsPassiveOn x (fun t ↦ y₁ t + y₂ t) (fun t ↦ E₁ t + E₂ t) (fun t ↦ ζ₁ t + ζ₂ t) t₀ := by
  refine ⟨bddBelow_add_fun h₁.bddBelow h₂.bddBelow,
    fun t ht ↦ add_nonneg (h₁.dissipation_nonneg ht) (h₂.dissipation_nonneg ht), fun t ht ↦ ?_⟩
  have hder := (h₁.hasDerivWithinAt ht).add (h₂.hasDerivWithinAt ht)
  convert hder using 1
  rw [inner_add_right]
  ring

/-- Negative-feedback interconnection of two passive one-port systems (`x₁ = u₁ - y₂` and
`x₂ = u₂ + y₁` for `t ≥ t₀`) satisfies the combined two-channel passivity power balance from
external inputs `(u₁, u₂)` to outputs `(y₁, y₂)` with lower-bounded total stored energy `E₁ + E₂`
and non-negative dissipation `ζ₁ + ζ₂`. -/
theorem IsPassiveOn.negativeFeedback
    {x₁ y₁ x₂ y₂ u₁ u₂ : ℝ → E} {E₁ E₂ ζ₁ ζ₂ : ℝ → ℝ} {t₀ : ℝ}
    (h₁ : IsPassiveOn x₁ y₁ E₁ ζ₁ t₀) (h₂ : IsPassiveOn x₂ y₂ E₂ ζ₂ t₀)
    (hfb₁ : ∀ t ≥ t₀, x₁ t = u₁ t - y₂ t) (hfb₂ : ∀ t ≥ t₀, x₂ t = u₂ t + y₁ t) :
    BddBelow ((fun t ↦ E₁ t + E₂ t) '' Set.Ici t₀) ∧
      (∀ t ≥ t₀, 0 ≤ ζ₁ t + ζ₂ t) ∧
      (∀ t ≥ t₀, HasDerivWithinAt (fun s ↦ E₁ s + E₂ s)
        ((⟪u₁ t, y₁ t⟫_ℝ + ⟪u₂ t, y₂ t⟫_ℝ) - (ζ₁ t + ζ₂ t)) (Set.Ici t₀) t) := by
  refine ⟨bddBelow_add_fun h₁.bddBelow h₂.bddBelow,
    fun t ht ↦ add_nonneg (h₁.dissipation_nonneg ht) (h₂.dissipation_nonneg ht), fun t ht ↦ ?_⟩
  have hder := (h₁.hasDerivWithinAt ht).add (h₂.hasDerivWithinAt ht)
  have hinner : ⟪u₁ t, y₁ t⟫_ℝ + ⟪u₂ t, y₂ t⟫_ℝ = ⟪x₁ t, y₁ t⟫_ℝ + ⟪x₂ t, y₂ t⟫_ℝ := by
    rw [hfb₁ t ht, hfb₂ t ht, inner_sub_left, inner_add_left, real_inner_comm (y₂ t) (y₁ t)]
    ring
  convert hder using 1
  rw [hinner]
  ring

/-- Cascade interconnection of two passive two-port systems (`x_r₁ = x_o₂` and `y_r₁ = y_o₂` for
`t ≥ t₀`) is two-port passive from `(x_o₁, y_o₁)` to `(x_r₂, y_r₂)` with stored energy `E₁ + E₂`
and dissipation `ζ₁ + ζ₂`. -/
theorem IsTwoPortPassiveOn.cascade
    {x_o₁ y_o₁ x_r₁ y_r₁ x_o₂ y_o₂ x_r₂ y_r₂ : ℝ → E} {E₁ E₂ ζ₁ ζ₂ : ℝ → ℝ} {t₀ : ℝ}
    (h₁ : IsTwoPortPassiveOn x_o₁ y_o₁ x_r₁ y_r₁ E₁ ζ₁ t₀)
    (h₂ : IsTwoPortPassiveOn x_o₂ y_o₂ x_r₂ y_r₂ E₂ ζ₂ t₀)
    (hx_link : ∀ t ≥ t₀, x_r₁ t = x_o₂ t) (hy_link : ∀ t ≥ t₀, y_r₁ t = y_o₂ t) :
    IsTwoPortPassiveOn x_o₁ y_o₁ x_r₂ y_r₂ (fun t ↦ E₁ t + E₂ t) (fun t ↦ ζ₁ t + ζ₂ t) t₀ := by
  refine ⟨bddBelow_add_fun h₁.bddBelow h₂.bddBelow,
    fun t ht ↦ add_nonneg (h₁.dissipation_nonneg ht) (h₂.dissipation_nonneg ht), fun t ht ↦ ?_⟩
  have hder := (h₁.hasDerivWithinAt ht).add (h₂.hasDerivWithinAt ht)
  convert hder using 1
  simp only [twoPortPower_apply, hx_link t ht, hy_link t ht]
  ring

end PassivityCalculus

/-! ### 2. Two-Port Power and Wave Power Equivalence (Section 3.2) -/

section WavePowerEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sq_sub_norm_sq_operator_wave {b : ℝ} (hb : 0 < b) (x y : E) :
    ‖(operatorWaveEquiv hb (x, y)).1‖ ^ 2 - ‖(operatorWaveEquiv hb (x, y)).2‖ ^ 2 =
      2 * ⟪x, y⟫_ℝ := by
  have h1 : ⟪waveBeta b • x, waveAlpha b • y⟫_ℝ = (waveAlpha b * waveBeta b) * ⟪x, y⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : ⟪waveAlpha b • y, waveBeta b • x⟫_ℝ = (waveAlpha b * waveBeta b) * ⟪x, y⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    ring
  rw [operatorWaveEquiv_apply]
  dsimp only
  rw [neg_add_eq_sub, norm_add_sq_real, norm_sub_sq_real, h1, h2]
  calc
    (‖waveBeta b • x‖ ^ 2 + 2 * (waveAlpha b * waveBeta b * ⟪x, y⟫_ℝ) + ‖waveAlpha b • y‖ ^ 2) -
        (‖waveAlpha b • y‖ ^ 2 - 2 * (waveAlpha b * waveBeta b * ⟪x, y⟫_ℝ) +
          ‖waveBeta b • x‖ ^ 2)
        = 2 * (2 * waveAlpha b * waveBeta b) * ⟪x, y⟫_ℝ := by ring
    _ = 2 * ⟪x, y⟫_ℝ := by rw [two_mul_waveAlpha_mul_waveBeta hb, mul_one]

private lemma norm_sq_sub_norm_sq_remote_wave {b : ℝ} (hb : 0 < b) (x y : E) :
    ‖(remoteWaveEquiv hb (x, y)).1‖ ^ 2 - ‖(remoteWaveEquiv hb (x, y)).2‖ ^ 2 =
      -(2 * ⟪x, y⟫_ℝ) := by
  have h1 : ⟪waveAlpha b • y, waveBeta b • x⟫_ℝ = (waveAlpha b * waveBeta b) * ⟪x, y⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    ring
  have h2 : ⟪waveBeta b • x, waveAlpha b • y⟫_ℝ = (waveAlpha b * waveBeta b) * ⟪x, y⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [remoteWaveEquiv_apply]
  dsimp only
  rw [neg_add_eq_sub, norm_sub_sq_real, norm_add_sq_real, h1, h2]
  calc
    (‖waveAlpha b • y‖ ^ 2 - 2 * (waveAlpha b * waveBeta b * ⟪x, y⟫_ℝ) + ‖waveBeta b • x‖ ^ 2) -
        (‖waveBeta b • x‖ ^ 2 + 2 * (waveAlpha b * waveBeta b * ⟪x, y⟫_ℝ) +
          ‖waveAlpha b • y‖ ^ 2)
        = -(2 * (2 * waveAlpha b * waveBeta b) * ⟪x, y⟫_ℝ) := by ring
    _ = -(2 * ⟪x, y⟫_ℝ) := by rw [two_mul_waveAlpha_mul_waveBeta hb, mul_one]

/-- Exact equivalence between instantaneous two-port power flow `twoPortPower x_o y_o x_r y_r t`
and wave power flow `wavePower u_o v_o u_r v_r t` under the forward wave scattering
transformations (`0 < b`). -/
theorem twoPortPower_eq_wavePower
    {b : ℝ} (hb : 0 < b) (x_o y_o x_r y_r : ℝ → E) (t : ℝ) :
    twoPortPower x_o y_o x_r y_r t =
      wavePower
        (fun s ↦ (operatorWaveEquiv hb (x_o s, y_o s)).1)
        (fun s ↦ (operatorWaveEquiv hb (x_o s, y_o s)).2)
        (fun s ↦ (remoteWaveEquiv hb (x_r s, y_r s)).1)
        (fun s ↦ (remoteWaveEquiv hb (x_r s, y_r s)).2) t := by
  have ho := norm_sq_sub_norm_sq_operator_wave hb (x_o t) (y_o t)
  have hr := norm_sq_sub_norm_sq_remote_wave hb (x_r t) (y_r t)
  rw [twoPortPower_apply, wavePower_apply]
  linarith

/-- Inverse wave-scattering form of `twoPortPower_eq_wavePower`: expressing two-port power in
terms of wave signals `(u_o, v_o, u_r, v_r)` mapped via `(operatorWaveEquiv hb).symm` and
`(remoteWaveEquiv hb).symm` (`0 < b`). -/
theorem twoPortPower_eq_wavePower_of_symm
    {b : ℝ} (hb : 0 < b) (u_o v_o u_r v_r : ℝ → E) (t : ℝ) :
    twoPortPower
      (fun s ↦ ((operatorWaveEquiv hb).symm (u_o s, v_o s)).1)
      (fun s ↦ ((operatorWaveEquiv hb).symm (u_o s, v_o s)).2)
      (fun s ↦ ((remoteWaveEquiv hb).symm (u_r s, v_r s)).1)
      (fun s ↦ ((remoteWaveEquiv hb).symm (u_r s, v_r s)).2) t =
      wavePower u_o v_o u_r v_r t := by
  have h := twoPortPower_eq_wavePower hb
    (fun s ↦ ((operatorWaveEquiv hb).symm (u_o s, v_o s)).1)
    (fun s ↦ ((operatorWaveEquiv hb).symm (u_o s, v_o s)).2)
    (fun s ↦ ((remoteWaveEquiv hb).symm (u_r s, v_r s)).1)
    (fun s ↦ ((remoteWaveEquiv hb).symm (u_r s, v_r s)).2) t
  simpa only [Prod.mk.eta, LinearEquiv.apply_symm_apply] using h

/-- Wave passivity integral inequality: for a two-port passive system on `[t₀, t]` (`t₀ ≤ t`) with
`E_stor t₀ ≤ E_stor t`, the integrated outgoing wave energy is bounded by the integrated incoming
wave energy. -/
theorem integral_outputWave_le_integral_inputWave
    {b : ℝ} (hb : 0 < b) {x_o y_o x_r y_r : ℝ → E} {E_stor ζ : ℝ → ℝ} {t₀ t : ℝ}
    (hp : IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ t₀) (ht : t₀ ≤ t)
    (hE_le : E_stor t₀ ≤ E_stor t)
    (hpow_cont : ContinuousOn (twoPortPower x_o y_o x_r y_r) (Set.Icc t₀ t))
    (hζ_cont : ContinuousOn ζ (Set.Icc t₀ t))
    (hu_cont : ContinuousOn
      (fun s ↦ (1 / 2 : ℝ) *
        (‖(operatorWaveEquiv hb (x_o s, y_o s)).1‖ ^ 2 +
          ‖(remoteWaveEquiv hb (x_r s, y_r s)).1‖ ^ 2)) (Set.Icc t₀ t))
    (hv_cont : ContinuousOn
      (fun s ↦ (1 / 2 : ℝ) *
        (‖(operatorWaveEquiv hb (x_o s, y_o s)).2‖ ^ 2 +
          ‖(remoteWaveEquiv hb (x_r s, y_r s)).2‖ ^ 2)) (Set.Icc t₀ t)) :
    (∫ s in t₀..t, (1 / 2 : ℝ) *
      (‖(operatorWaveEquiv hb (x_o s, y_o s)).2‖ ^ 2 +
        ‖(remoteWaveEquiv hb (x_r s, y_r s)).2‖ ^ 2)) ≤
      ∫ s in t₀..t, (1 / 2 : ℝ) *
        (‖(operatorWaveEquiv hb (x_o s, y_o s)).1‖ ^ 2 +
          ‖(remoteWaveEquiv hb (x_r s, y_r s)).1‖ ^ 2) := by
  have hE_cont : ContinuousOn E_stor (Set.Icc t₀ t) :=
    hp.continuousOn.mono Set.Icc_subset_Ici_self
  have hderiv : ∀ s ∈ Set.Ioo t₀ t, HasDerivAt E_stor (twoPortPower x_o y_o x_r y_r s - ζ s) s :=
    fun s hs ↦ (hp.hasDerivWithinAt hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have hint_pow : IntervalIntegrable (twoPortPower x_o y_o x_r y_r) volume t₀ t :=
    hpow_cont.intervalIntegrable_of_Icc ht
  have hint_ζ : IntervalIntegrable ζ volume t₀ t :=
    hζ_cont.intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hE_cont hderiv
    (hint_pow.sub hint_ζ)
  rw [intervalIntegral.integral_sub hint_pow hint_ζ] at hftc
  have hζ_nonneg : 0 ≤ ∫ s in t₀..t, ζ s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ hp.dissipation_nonneg hs.1
  have hpow_nonneg : 0 ≤ ∫ s in t₀..t, twoPortPower x_o y_o x_r y_r s := by linarith
  have hsplit : ∀ s : ℝ,
      twoPortPower x_o y_o x_r y_r s =
        (1 / 2 : ℝ) *
          (‖(operatorWaveEquiv hb (x_o s, y_o s)).1‖ ^ 2 +
            ‖(remoteWaveEquiv hb (x_r s, y_r s)).1‖ ^ 2) -
        (1 / 2 : ℝ) *
          (‖(operatorWaveEquiv hb (x_o s, y_o s)).2‖ ^ 2 +
            ‖(remoteWaveEquiv hb (x_r s, y_r s)).2‖ ^ 2) := fun s ↦ by
    rw [twoPortPower_eq_wavePower hb x_o y_o x_r y_r s, wavePower_apply]
    ring
  simp_rw [hsplit] at hpow_nonneg
  rw [intervalIntegral.integral_sub (hu_cont.intervalIntegrable_of_Icc ht)
    (hv_cont.intervalIntegrable_of_Icc ht)] at hpow_nonneg
  linarith

end WavePowerEquivalence

/-! ### 3. Section 4: Delayed Power Transmission Non-Passivity and Wave Losslessness -/

section DelayedChannels

/-- Leibniz rule for a constant-width sliding-window integral `r ↦ ∫ s in (r - τ)..r, g s`
when `g : ℝ → ℝ` is continuous. -/
private theorem hasDerivAt_integral_sub_const_self {g : ℝ → ℝ} (hg : Continuous g) (τ t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ s in (r - τ)..r, g s) (g t - g (t - τ)) t := by
  let G : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s
  have hG : ∀ r : ℝ, HasDerivAt G (g r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
      (hg.stronglyMeasurableAtFilter volume (𝓝 r)) hg.continuousAt
  have hshift : HasDerivAt (fun r : ℝ ↦ r - τ) 1 t := (hasDerivAt_id t).sub_const τ
  have hG_sub : HasDerivAt (fun r : ℝ ↦ G (r - τ)) (g (t - τ)) t := by
    simpa only [Function.comp_def, mul_one] using (hG (t - τ)).comp t hshift
  have heq : (fun r : ℝ ↦ ∫ s in (r - τ)..r, g s) = fun r : ℝ ↦ G r - G (r - τ) := by
    ext r
    have hadj : (∫ s in (0 : ℝ)..(r - τ), g s) + (∫ s in (r - τ)..r, g s) =
        ∫ s in (0 : ℝ)..r, g s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 (r - τ)) (hg.intervalIntegrable (r - τ) r)
    linarith
  rw [heq]
  exact (hG t).sub hG_sub

section DelayedPowerNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Candidate delayed-power storage functional
`E_delay(t) = ∫ s in (t - τ)..t, ((b / 2) * ‖x_o s‖² + (1 / (2 * b)) * ‖y_r s‖²)` from Section 4
(line 210). -/
noncomputable def delayedPowerStorage (b τ : ℝ) (x_o y_r : ℝ → E) (t : ℝ) : ℝ :=
  ∫ s in (t - τ)..t, ((b / 2) * ‖x_o s‖ ^ 2 + (1 / (2 * b)) * ‖y_r s‖ ^ 2)

/-- Definitional unfolding of `delayedPowerStorage`. -/
theorem delayedPowerStorage_def (b τ : ℝ) (x_o y_r : ℝ → E) (t : ℝ) :
    delayedPowerStorage b τ x_o y_r t =
      ∫ s in (t - τ)..t, ((b / 2) * ‖x_o s‖ ^ 2 + (1 / (2 * b)) * ‖y_r s‖ ^ 2) := rfl

/-- Time derivative of `delayedPowerStorage b τ x_o y_r` for continuous signals `x_o, y_r`. -/
theorem hasDerivAt_delayedPowerStorage
    (b τ : ℝ) {x_o y_r : ℝ → E} (hxo : Continuous x_o) (hyr : Continuous y_r) (t : ℝ) :
    HasDerivAt (delayedPowerStorage b τ x_o y_r)
      (((b / 2) * ‖x_o t‖ ^ 2 + (1 / (2 * b)) * ‖y_r t‖ ^ 2) -
        ((b / 2) * ‖x_o (t - τ)‖ ^ 2 + (1 / (2 * b)) * ‖y_r (t - τ)‖ ^ 2)) t := by
  have hcont : Continuous (fun s : ℝ ↦ (b / 2) * ‖x_o s‖ ^ 2 + (1 / (2 * b)) * ‖y_r s‖ ^ 2) :=
    (continuous_const.mul (hxo.norm.pow 2)).add (continuous_const.mul (hyr.norm.pow 2))
  rw [funext (delayedPowerStorage_def b τ x_o y_r)]
  exact hasDerivAt_integral_sub_const_self hcont τ t

end DelayedPowerNormed

section DelayedPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algebraic square-expansion identity for two-port power flow:
for any `b > 0` and vectors `x_o, y_o, x_r, y_r ∈ E`,
`twoPortPower x_o y_o x_r y_r t` equals the six-term quadratic decomposition in `1 / (2b)` and
`b / 2`. -/
theorem twoPortPower_eq_expanded_sq
    {b : ℝ} (hb : 0 < b) (x_o y_o x_r y_r : ℝ → E) (t : ℝ) :
    twoPortPower x_o y_o x_r y_r t =
      (1 / (2 * b)) * ‖y_o t‖ ^ 2 + (b / 2) * ‖x_o t‖ ^ 2 -
          (1 / (2 * b)) * ‖y_o t - b • x_o t‖ ^ 2 +
        ((1 / (2 * b)) * ‖y_r t‖ ^ 2 + (b / 2) * ‖x_r t‖ ^ 2 -
          (1 / (2 * b)) * ‖y_r t + b • x_r t‖ ^ 2) := by
  have hbne : b ≠ 0 := hb.ne'
  have ho :
      (1 / (2 * b)) * ‖y_o t‖ ^ 2 + (b / 2) * ‖x_o t‖ ^ 2 -
        (1 / (2 * b)) * ‖y_o t - b • x_o t‖ ^ 2 = ⟪x_o t, y_o t⟫_ℝ := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hb.le, real_inner_smul_right,
      real_inner_comm]
    field_simp [hbne]
    ring
  have hr :
      (1 / (2 * b)) * ‖y_r t‖ ^ 2 + (b / 2) * ‖x_r t‖ ^ 2 -
        (1 / (2 * b)) * ‖y_r t + b • x_r t‖ ^ 2 = -⟪x_r t, y_r t⟫_ℝ := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hb.le, real_inner_smul_right,
      real_inner_comm]
    field_simp [hbne]
    ring
  rw [twoPortPower_apply, ho, hr, sub_eq_add_neg]

/-- Candidate delayed-power dissipation expression
`ζ_delay(t) = (1 / b) * ‖y_o t‖² - (1 / (2 * b)) * ‖y_o t - b • x_o t‖² +`
`b * ‖x_r t‖² - (1 / (2 * b)) * ‖y_r t + b • x_r t‖²` from Section 4 (lines 214–215). -/
noncomputable def delayedPowerDissipation (b : ℝ) (x_o y_o x_r y_r : ℝ → E) (t : ℝ) : ℝ :=
  (1 / b) * ‖y_o t‖ ^ 2 - (1 / (2 * b)) * ‖y_o t - b • x_o t‖ ^ 2 +
    b * ‖x_r t‖ ^ 2 - (1 / (2 * b)) * ‖y_r t + b • x_r t‖ ^ 2

/-- Delayed power-variable decomposition: under `x_r t = x_o (t - τ)` and
`y_o t = y_r (t - τ)` (`0 < b`), the two-port power flow decomposes as
`delayedPowerDissipation b x_o y_o x_r y_r t + d/dt (delayedPowerStorage b τ x_o y_r)`. -/
theorem twoPortPower_delayed_decomposition
    {b : ℝ} (hb : 0 < b) (τ : ℝ) {x_o y_o x_r y_r : ℝ → E}
    (hxo : Continuous x_o) (hyr : Continuous y_r)
    (hxr : ∀ s : ℝ, x_r s = x_o (s - τ)) (hyo : ∀ s : ℝ, y_o s = y_r (s - τ)) (t : ℝ) :
    HasDerivAt (delayedPowerStorage b τ x_o y_r)
      (twoPortPower x_o y_o x_r y_r t - delayedPowerDissipation b x_o y_o x_r y_r t) t := by
  have hbne : b ≠ 0 := hb.ne'
  have hder := hasDerivAt_delayedPowerStorage b τ hxo hyr t
  convert hder using 1
  rw [twoPortPower_eq_expanded_sq hb x_o y_o x_r y_r t, delayedPowerDissipation, hxr t, hyo t]
  field_simp [hbne]
  ring

/-- Indefiniteness of `delayedPowerDissipation` (Section 4, line 217): for every `b > 0`, `τ > 0`,
and nontrivial inner product space `E`, there exist continuous signals satisfying the delayed
power-variable transmission laws such that `delayedPowerDissipation` is strictly
negative at `t = τ`. -/
theorem exists_delayedPowerDissipation_neg
    [Nontrivial E] {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ) :
    ∃ (x_o y_o x_r y_r : ℝ → E),
      Continuous x_o ∧ Continuous y_r ∧
      (∀ s : ℝ, x_r s = x_o (s - τ)) ∧
      (∀ s : ℝ, y_o s = y_r (s - τ)) ∧
      delayedPowerDissipation b x_o y_o x_r y_r τ < 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x_o : ℝ → E := fun s ↦ max 0 (s / τ) • v
  let y_r : ℝ → E := fun _ ↦ 0
  let x_r : ℝ → E := fun s ↦ x_o (s - τ)
  let y_o : ℝ → E := fun s ↦ y_r (s - τ)
  have hxo : Continuous x_o :=
    (continuous_const.max (continuous_id.div_const τ)).smul continuous_const
  refine ⟨x_o, y_o, x_r, y_r, hxo, continuous_const, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  have hxτ : x_o τ = v := by
    have hdiv : τ / τ = 1 := div_self hτ.ne'
    simp [x_o, hdiv]
  have hx0 : x_o (τ - τ) = 0 := by simp [x_o]
  have hval : delayedPowerDissipation b x_o y_o x_r y_r τ = -(b / 2) * ‖v‖ ^ 2 := by
    have hbne : b ≠ 0 := hb.ne'
    simp only [delayedPowerDissipation, x_r, y_o, y_r, hxτ, hx0, zero_add, smul_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_sub,
      norm_neg, norm_smul, Real.norm_of_nonneg hb.le, mul_pow]
    field_simp [hbne]
    ring
  rw [hval]
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith

/-- Non-passivity of delayed power-variable transmission (Section 4, line 217): for every positive
communication delay `τ > 0` and every nontrivial real inner product space `E`, there exist smooth
signals `(x_o, y_o, x_r, y_r)` satisfying `x_r t = x_o (t - τ)` and `y_o t = y_r (t - τ)` such
that no lower-bounded storage function `E_stor` and non-negative dissipation `ζ` make the channel
two-port passive on `[0, ∞)`. -/
theorem not_isTwoPortPassiveOn_delayed_power
    [Nontrivial E] {τ : ℝ} (hτ : 0 < τ) :
    ∃ (x_o y_o x_r y_r : ℝ → E),
      Continuous x_o ∧ Continuous y_r ∧
      (∀ t : ℝ, x_r t = x_o (t - τ)) ∧
      (∀ t : ℝ, y_o t = y_r (t - τ)) ∧
      ∀ (E_stor ζ : ℝ → ℝ), ¬ IsTwoPortPassiveOn x_o y_o x_r y_r E_stor ζ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := (‖v‖)⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he_inner : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  let ω : ℝ := Real.pi / (2 * τ)
  have hωτ : ω * τ = Real.pi / 2 := by
    dsimp only [ω]
    field_simp [hτ.ne']
  let x_o : ℝ → E := fun t ↦ Real.sin (ω * t) • e
  let y_r : ℝ → E := fun t ↦ (-Real.cos (ω * t)) • e
  let x_r : ℝ → E := fun t ↦ x_o (t - τ)
  let y_o : ℝ → E := fun t ↦ y_r (t - τ)
  have hxo_cont : Continuous x_o :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const
  have hyr_cont : Continuous y_r :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg).smul continuous_const
  have hpow_neg_one : ∀ t : ℝ, twoPortPower x_o y_o x_r y_r t = -1 := by
    intro t
    have harg : ω * (t - τ) = ω * t - Real.pi / 2 := by
      calc
        ω * (t - τ) = ω * t - ω * τ := mul_sub ω t τ
        _ = ω * t - Real.pi / 2 := by rw [hωτ]
    have hxr_eq : x_r t = (-Real.cos (ω * t)) • e := by
      simp only [x_r, x_o, harg, Real.sin_sub_pi_div_two]
    have hyo_eq : y_o t = (-Real.sin (ω * t)) • e := by
      simp only [y_o, y_r, harg, Real.cos_sub_pi_div_two]
    rw [twoPortPower_apply, hyo_eq, hxr_eq]
    simp only [x_o, y_r, real_inner_smul_left, real_inner_smul_right, he_inner, mul_one]
    have htrig := Real.sin_sq_add_cos_sq (ω * t)
    linarith [sq (Real.sin (ω * t)), sq (Real.cos (ω * t))]
  refine ⟨x_o, y_o, x_r, y_r, hxo_cont, hyr_cont, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro E_stor ζ hp
  rcases hp.bddBelow with ⟨M, hM⟩
  let T : ℝ := max 1 (E_stor 0 - M + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hE_cont : ContinuousOn E_stor (Set.Icc 0 T) :=
    hp.continuousOn.mono Set.Icc_subset_Ici_self
  have hdiff : DifferentiableOn ℝ E_stor (interior (Set.Icc (0 : ℝ) T)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact ((hp.hasDerivWithinAt ht.1.le).hasDerivAt
      (Ici_mem_nhds ht.1)).differentiableAt.differentiableWithinAt
  have hle_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) T), deriv E_stor t ≤ -1 := by
    intro t ht
    rw [interior_Icc] at ht
    have hd := ((hp.hasDerivWithinAt ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).deriv
    have hζ := hp.dissipation_nonneg ht.1.le
    rw [hd, hpow_neg_one t]
    linarith
  have hsub_le := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le hE_cont hdiff hle_deriv
    0 (left_mem_Icc.mpr hT_pos.le) T (right_mem_Icc.mpr hT_pos.le) hT_pos.le
  have hMT : M ≤ E_stor T := hM ⟨T, hT_pos.le, rfl⟩
  have hT_ge : E_stor 0 - M + 1 ≤ T := le_max_right _ _
  linarith

end DelayedPower

section DelayedWaveNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Stored wave energy in the delayed wave-variable channel:
`E_wave(t) = ∫ s in (t - τ)..t, (1 / 2) * (‖u_o s‖² + ‖u_r s‖²)` (Section 4, line 229). -/
noncomputable def delayedWaveStorage (τ : ℝ) (u_o u_r : ℝ → E) (t : ℝ) : ℝ :=
  ∫ s in (t - τ)..t, (1 / 2 : ℝ) * (‖u_o s‖ ^ 2 + ‖u_r s‖ ^ 2)

/-- Definitional unfolding of `delayedWaveStorage`. -/
theorem delayedWaveStorage_def (τ : ℝ) (u_o u_r : ℝ → E) (t : ℝ) :
    delayedWaveStorage τ u_o u_r t =
      ∫ s in (t - τ)..t, (1 / 2 : ℝ) * (‖u_o s‖ ^ 2 + ‖u_r s‖ ^ 2) := rfl

/-- Nonnegativity of `delayedWaveStorage τ u_o u_r t` for every `τ ≥ 0` and `t : ℝ`. -/
theorem delayedWaveStorage_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (u_o u_r : ℝ → E) (t : ℝ) :
    0 ≤ delayedWaveStorage τ u_o u_r t :=
  intervalIntegral.integral_nonneg (sub_le_self t hτ) fun _ _ ↦ by positivity

/-- Time derivative of `delayedWaveStorage τ u_o u_r` for continuous wave signals `u_o, u_r`. -/
theorem hasDerivAt_delayedWaveStorage
    (τ : ℝ) {u_o u_r : ℝ → E} (huo : Continuous u_o) (hur : Continuous u_r) (t : ℝ) :
    HasDerivAt (delayedWaveStorage τ u_o u_r)
      ((1 / 2 : ℝ) * (‖u_o t‖ ^ 2 + ‖u_r t‖ ^ 2) -
        (1 / 2 : ℝ) * (‖u_o (t - τ)‖ ^ 2 + ‖u_r (t - τ)‖ ^ 2)) t := by
  have hcont : Continuous (fun s : ℝ ↦ (1 / 2 : ℝ) * (‖u_o s‖ ^ 2 + ‖u_r s‖ ^ 2)) :=
    continuous_const.mul ((huo.norm.pow 2).add (hur.norm.pow 2))
  rw [funext (delayedWaveStorage_def τ u_o u_r)]
  exact hasDerivAt_integral_sub_const_self hcont τ t

/-- Instantaneous wave power equals the time derivative of `delayedWaveStorage` under delayed
wave transmission `v_o t = u_r (t - τ)` and `v_r t = u_o (t - τ)` (Section 4, lines 227–229). -/
theorem wavePower_eq_deriv_delayedWaveStorage
    (τ : ℝ) {u_o v_o u_r v_r : ℝ → E} (huo : Continuous u_o) (hur : Continuous u_r)
    (hvo : ∀ s : ℝ, v_o s = u_r (s - τ)) (hvr : ∀ s : ℝ, v_r s = u_o (s - τ)) (t : ℝ) :
    HasDerivAt (delayedWaveStorage τ u_o u_r) (wavePower u_o v_o u_r v_r t) t := by
  have hder := hasDerivAt_delayedWaveStorage τ huo hur t
  convert hder using 1
  rw [wavePower_apply, hvo t, hvr t]
  ring

/-- Integral passivity energy bound for delayed wave-variable transmission on `[t₀, t]` (`t₀ ≤ t`,
`τ ≥ 0`): the outgoing wave energy on `[t₀, t]` is bounded by the initial stored wave energy
`delayedWaveStorage τ u_o u_r t₀` plus the incoming wave energy on `[t₀, t]`. -/
theorem integral_delayedWave_passivity_bound
    {τ : ℝ} (hτ : 0 ≤ τ) {u_o v_o u_r v_r : ℝ → E}
    (huo : Continuous u_o) (hur : Continuous u_r)
    (hvo : ∀ s : ℝ, v_o s = u_r (s - τ)) (hvr : ∀ s : ℝ, v_r s = u_o (s - τ))
    {t₀ t : ℝ} (ht : t₀ ≤ t) :
    (∫ s in t₀..t, (1 / 2 : ℝ) * (‖v_o s‖ ^ 2 + ‖v_r s‖ ^ 2)) ≤
      delayedWaveStorage τ u_o u_r t₀ +
        ∫ s in t₀..t, (1 / 2 : ℝ) * (‖u_o s‖ ^ 2 + ‖u_r s‖ ^ 2) := by
  have hu_cont : Continuous (fun s : ℝ ↦ (1 / 2 : ℝ) * (‖u_o s‖ ^ 2 + ‖u_r s‖ ^ 2)) :=
    continuous_const.mul ((huo.norm.pow 2).add (hur.norm.pow 2))
  have hv_eq : ∀ s : ℝ,
      (1 / 2 : ℝ) * (‖v_o s‖ ^ 2 + ‖v_r s‖ ^ 2) =
        (1 / 2 : ℝ) * (‖u_o (s - τ)‖ ^ 2 + ‖u_r (s - τ)‖ ^ 2) := fun s ↦ by
    rw [hvo s, hvr s]
    ring
  have hv_cont : Continuous (fun s : ℝ ↦ (1 / 2 : ℝ) * (‖v_o s‖ ^ 2 + ‖v_r s‖ ^ 2)) := by
    simp_rw [hv_eq]
    exact hu_cont.comp (continuous_id.sub continuous_const)
  have hsplit : wavePower u_o v_o u_r v_r =
      fun s ↦ (1 / 2 : ℝ) * (‖u_o s‖ ^ 2 + ‖u_r s‖ ^ 2) -
        (1 / 2 : ℝ) * (‖v_o s‖ ^ 2 + ‖v_r s‖ ^ 2) := by
    ext s
    rw [wavePower_apply]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun s _ ↦ (hasDerivAt_delayedWaveStorage τ huo hur s).continuousAt.continuousWithinAt)
    (fun s _ ↦ wavePower_eq_deriv_delayedWaveStorage τ huo hur hvo hvr s)
    (by rw [hsplit]; exact (hu_cont.sub hv_cont).intervalIntegrable t₀ t)
  rw [hsplit, intervalIntegral.integral_sub (hu_cont.intervalIntegrable t₀ t)
    (hv_cont.intervalIntegrable t₀ t)] at hftc
  have hnonneg := delayedWaveStorage_nonneg hτ u_o u_r t
  linarith

end DelayedWaveNormed

section DelayedWaveInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Main Wave-Passivity Theorem (Section 4, lines 221–230):**
Under wave-variable transmission with arbitrary constant communication delay `τ ≥ 0`
(`v_o t = u_r (t - τ)`, `v_r t = u_o (t - τ)`), the two-port communication channel with port
variables mapped via `(operatorWaveEquiv hb).symm` and `(remoteWaveEquiv hb).symm` (`0 < b`) is
two-port lossless (`IsTwoPortLosslessOn`, hence two-port passive with zero dissipation) on
`[t₀, ∞)` for every `t₀ : ℝ`. -/
theorem isTwoPortLosslessOn_delayed_wave
    {b τ : ℝ} (hb : 0 < b) (hτ : 0 ≤ τ) {u_o v_o u_r v_r : ℝ → E}
    (huo : Continuous u_o) (hur : Continuous u_r)
    (hvo : ∀ s : ℝ, v_o s = u_r (s - τ)) (hvr : ∀ s : ℝ, v_r s = u_o (s - τ)) (t₀ : ℝ) :
    IsTwoPortLosslessOn
      (fun s ↦ ((operatorWaveEquiv hb).symm (u_o s, v_o s)).1)
      (fun s ↦ ((operatorWaveEquiv hb).symm (u_o s, v_o s)).2)
      (fun s ↦ ((remoteWaveEquiv hb).symm (u_r s, v_r s)).1)
      (fun s ↦ ((remoteWaveEquiv hb).symm (u_r s, v_r s)).2)
      (delayedWaveStorage τ u_o u_r) t₀ := by
  refine IsTwoPortLosslessOn.of_hasDerivAt
    ⟨0, fun _ ⟨s, _, hEq⟩ ↦ hEq ▸ delayedWaveStorage_nonneg hτ u_o u_r s⟩ fun t _ ↦ ?_
  rw [twoPortPower_eq_wavePower_of_symm hb u_o v_o u_r v_r t]
  exact wavePower_eq_deriv_delayedWaveStorage τ huo hur hvo hvr t

end DelayedWaveInner

end DelayedChannels

/-! ### 4. Impedance-Matched Termination and Predictor-Coupled Wave Equations -/

section TerminatedEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Passivity of the operator-end impedance termination: when
`u_o = waveBeta b • x_o` and `y_o = (b / 2) • x_o + waveBeta b • v_o` (`0 < b`), the power
absorbed by the operator termination equals `(1 / 2) * ‖waveBeta b • x_o + v_o‖² ≥ 0`. -/
theorem operatorTermination_dissipation_identity
    {b : ℝ} (hb : 0 < b) {x_o y_o u_o v_o : E}
    (huo : u_o = waveBeta b • x_o)
    (hyo : y_o = (b / 2 : ℝ) • x_o + waveBeta b • v_o) :
    ⟪x_o, y_o⟫_ℝ - (1 / 2 : ℝ) * (‖u_o‖ ^ 2 - ‖v_o‖ ^ 2) =
      (1 / 2 : ℝ) * ‖waveBeta b • x_o + v_o‖ ^ 2 := by
  have hβsq : waveBeta b * waveBeta b = b / 2 := by rw [← sq, waveBeta_sq hb]
  rw [huo, hyo, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    norm_add_sq_real, norm_smul, Real.norm_of_nonneg (waveBeta_pos hb).le, real_inner_smul_left]
  calc
    (b / 2) * ⟪x_o, x_o⟫_ℝ + waveBeta b * ⟪x_o, v_o⟫_ℝ -
        (1 / 2) * ((waveBeta b * ‖x_o‖) ^ 2 - ‖v_o‖ ^ 2)
        = (b / 2) * ‖x_o‖ ^ 2 + waveBeta b * ⟪x_o, v_o⟫_ℝ -
            (1 / 2) * ((waveBeta b * waveBeta b) * ‖x_o‖ ^ 2) + (1 / 2) * ‖v_o‖ ^ 2 := by
          rw [real_inner_self_eq_norm_sq]
          ring
    _ = (1 / 2) * ((waveBeta b * waveBeta b) * ‖x_o‖ ^ 2 + 2 * (waveBeta b * ⟪x_o, v_o⟫_ℝ) +
          ‖v_o‖ ^ 2) := by
        rw [hβsq]
        ring
    _ = (1 / 2) * ((waveBeta b * ‖x_o‖) ^ 2 + 2 * (waveBeta b * ⟪x_o, v_o⟫_ℝ) + ‖v_o‖ ^ 2) := by
        ring

/-- Power identity for the remote-end impedance termination: when
`u_r = waveAlpha b • y_r` and `x_r = -(1 / (2 * b)) • y_r + waveAlpha b • v_r` (`0 < b`),
the net power from the wave port `(u_r, v_r)` into the remote port `(x_r, y_r)` is
`(1 / 2) * (‖u_r‖² - ‖v_r‖²) - ⟪x_r, y_r⟫_ℝ = (1 / b) * ‖y_r‖² -`
`(1 / 2) * ‖v_r + waveAlpha b • y_r‖²`. -/
theorem remoteTermination_power_identity
    {b : ℝ} (hb : 0 < b) {x_r y_r u_r v_r : E}
    (hur : u_r = waveAlpha b • y_r)
    (hxr : x_r = -(1 / (2 * b) : ℝ) • y_r + waveAlpha b • v_r) :
    (1 / 2 : ℝ) * (‖u_r‖ ^ 2 - ‖v_r‖ ^ 2) - ⟪x_r, y_r⟫_ℝ =
      (1 / b) * ‖y_r‖ ^ 2 - (1 / 2 : ℝ) * ‖v_r + waveAlpha b • y_r‖ ^ 2 := by
  have hαsq : waveAlpha b * waveAlpha b = 1 / (2 * b) := by rw [← sq, waveAlpha_sq hb]
  rw [hur, hxr, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    norm_add_sq_real, norm_smul, Real.norm_of_nonneg (waveAlpha_pos hb).le,
    real_inner_smul_right, real_inner_comm (y_r) (v_r)]
  calc
    (1 / 2) * ((waveAlpha b * ‖y_r‖) ^ 2 - ‖v_r‖ ^ 2) -
        (-(1 / (2 * b)) * ⟪y_r, y_r⟫_ℝ + waveAlpha b * ⟪y_r, v_r⟫_ℝ)
        = (1 / 2) * ((waveAlpha b * waveAlpha b) * ‖y_r‖ ^ 2) - (1 / 2) * ‖v_r‖ ^ 2 +
            (1 / (2 * b)) * ‖y_r‖ ^ 2 - waveAlpha b * ⟪y_r, v_r⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq]
          ring
    _ = (1 / b) * ‖y_r‖ ^ 2 -
          (1 / 2) * (‖v_r‖ ^ 2 + 2 * (waveAlpha b * ⟪y_r, v_r⟫_ℝ) +
            (waveAlpha b * waveAlpha b) * ‖y_r‖ ^ 2) := by
        rw [hαsq]
        ring
    _ = (1 / b) * ‖y_r‖ ^ 2 -
          (1 / 2) * (‖v_r‖ ^ 2 + 2 * (waveAlpha b * ⟪y_r, v_r⟫_ℝ) +
            (waveAlpha b * ‖y_r‖) ^ 2) := by
        ring

end TerminatedEnergy

section SmithWaveLoop

variable {E : Type*} [AddCommGroup E]

/-- Smith-predicted operator-end incoming wave variable:
`v_o(t) = u_r(t - τ) + y(t) - y(t - 2τ)`, where `u_r(t - τ) = v̂_o(t)` is the delayed remote
wave feedback and `y` is the internal plant wave model output. -/
def smithPredictedOperatorWave (τ : ℝ) (u_r y : ℝ → E) (t : ℝ) : E :=
  u_r (t - τ) + y t - y (t - 2 * τ)

/-- Definitional unfolding of `smithPredictedOperatorWave`. -/
theorem smithPredictedOperatorWave_def (τ : ℝ) (u_r y : ℝ → E) (t : ℝ) :
    smithPredictedOperatorWave τ u_r y t = u_r (t - τ) + y t - y (t - 2 * τ) := rfl

@[simp, grind =] theorem smithPredictedOperatorWave_apply (τ : ℝ) (u_r y : ℝ → E) (t : ℝ) :
    smithPredictedOperatorWave τ u_r y t = u_r (t - τ) + y t - y (t - 2 * τ) := rfl

end SmithWaveLoop

section SmithWaveFeedback

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Smith-predicted operator-end feedback force/velocity:
`y_o(t) = (b / 2) • x_o(t) + √(b / 2) • [u_r(t - τ) + y(t) - y(t - 2τ)]`. -/
noncomputable def smithPredictedOperatorFeedback (b τ : ℝ) (x_o u_r y : ℝ → E) (t : ℝ) : E :=
  (b / 2 : ℝ) • x_o t + waveBeta b • smithPredictedOperatorWave τ u_r y t

/-- Definitional unfolding of `smithPredictedOperatorFeedback`. -/
theorem smithPredictedOperatorFeedback_def (b τ : ℝ) (x_o u_r y : ℝ → E) (t : ℝ) :
    smithPredictedOperatorFeedback b τ x_o u_r y t =
      (b / 2 : ℝ) • x_o t + waveBeta b • (u_r (t - τ) + y t - y (t - 2 * τ)) := rfl

@[simp, grind =] theorem smithPredictedOperatorFeedback_apply (b τ : ℝ) (x_o u_r y : ℝ → E)
    (t : ℝ) :
    smithPredictedOperatorFeedback b τ x_o u_r y t =
      (b / 2 : ℝ) • x_o t + waveBeta b • (u_r (t - τ) + y t - y (t - 2 * τ)) := rfl

/-- Exact delay cancellation in the Smith-predicted wave loop: when the internal plant wave model
matches the delayed remote wave response (`y (t - 2 * τ) = u_r (t - τ)`), the predicted wave
reduces to the undelayed model wave `y t` and the operator feedback reduces to
`(b / 2) • x_o t + waveBeta b • y t`. -/
theorem smithPredictedOperatorFeedback_eq_of_exact_model
    (b τ : ℝ) (x_o u_r y : ℝ → E) (t : ℝ) (hmodel : y (t - 2 * τ) = u_r (t - τ)) :
    smithPredictedOperatorWave τ u_r y t = y t ∧
      smithPredictedOperatorFeedback b τ x_o u_r y t =
        (b / 2 : ℝ) • x_o t + waveBeta b • y t := by
  have hw : smithPredictedOperatorWave τ u_r y t = y t := by
    simp only [smithPredictedOperatorWave_apply, hmodel, add_sub_cancel_left]
  refine ⟨hw, ?_⟩
  rw [smithPredictedOperatorFeedback_def, hmodel, add_sub_cancel_left]

end SmithWaveFeedback

section MJWaveLoop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Remote-end Minimum Jerk (MJ) wave predictor (Section 4, lines 270–272): interpolates the
remote incoming wave trajectory from two observed operator wave samples `u_o t₁` and `u_o t₂` via
`mjtCurve t₁ t₂ (u_o t₁) (u_o t₂) t`. -/
noncomputable def mjPredictedRemoteWave (t₁ t₂ : ℝ) (u_o : ℝ → E) (t : ℝ) : E :=
  mjtCurve t₁ t₂ (u_o t₁) (u_o t₂) t

/-- Definitional unfolding of `mjPredictedRemoteWave`. -/
theorem mjPredictedRemoteWave_def (t₁ t₂ : ℝ) (u_o : ℝ → E) (t : ℝ) :
    mjPredictedRemoteWave t₁ t₂ u_o t = mjtCurve t₁ t₂ (u_o t₁) (u_o t₂) t := rfl

/-- Decoded remote-end input command using the MJ-predicted incoming wave `mjPredictedRemoteWave`
in the impedance-matched termination equation:
`x_r(t) = -(1 / (2 * b)) • y_r(t) + (1 / √(2 * b)) • v̂_r(t)`. -/
noncomputable def mjPredictedRemoteCommand (b t₁ t₂ : ℝ) (u_o y_r : ℝ → E) (t : ℝ) : E :=
  -(1 / (2 * b) : ℝ) • y_r t + waveAlpha b • mjPredictedRemoteWave t₁ t₂ u_o t

/-- Definitional unfolding of `mjPredictedRemoteCommand`. -/
theorem mjPredictedRemoteCommand_def (b t₁ t₂ : ℝ) (u_o y_r : ℝ → E) (t : ℝ) :
    mjPredictedRemoteCommand b t₁ t₂ u_o y_r t =
      -(1 / (2 * b) : ℝ) • y_r t + waveAlpha b • mjPredictedRemoteWave t₁ t₂ u_o t := rfl

/-- Exactness of `mjPredictedRemoteCommand` whenever the MJ predictor reproduces the delayed
operator wave `u_o (t - τ)` (in particular at the sample endpoints `t = t₁` and `t = t₂` when
`t₁ ≠ t₂`). -/
theorem mjPredictedRemoteCommand_eq_of_exact
    (b τ t₁ t₂ : ℝ) (u_o y_r : ℝ → E) (t : ℝ)
    (hexact : mjPredictedRemoteWave t₁ t₂ u_o t = u_o (t - τ)) :
    mjPredictedRemoteCommand b t₁ t₂ u_o y_r t =
      -(1 / (2 * b) : ℝ) • y_r t + waveAlpha b • u_o (t - τ) := by
  rw [mjPredictedRemoteCommand_def, hexact]

end MJWaveLoop

end Papers.arxiv_2408_07878
