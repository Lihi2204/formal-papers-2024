module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andras Balogh, Tamer Oraby, "Stochastic
   games of parental vaccination decision making and bounded rationality", arXiv:2411.05369,
   https://arxiv.org/abs/2411.05369v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05369.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formal Counterexamples to Unqualified Claims in `arXiv:2411.05369`

This module formalizes under standard Lean axioms three explicit counterexamples on genuine
`ModelParams` and `IsCoupledSIRSolution` / invariant-simplex trajectories demonstrating the
precise boundaries of two theorems in Balogh and Oraby (`arXiv:2411.05369`, `main_2.tex`):

1. **`counterexample_thm_vax_part1_positive_delta`** (`main_2.tex:373`, Theorem `\ref{thm:vax}`,
   Part 1): for `μ = 1`, `γ = 1`, `β = 16`, `κ = 1`, `δ = 1 / 16 > 0`, `ω = 3 / 32`, and
   `σ₁ = σ₂ = σ₃ = 0`, we have `R₀ = R₀^s = 8 > 1` and an interior endemic equilibrium
   `E₅ = (1 / 8, 1 / 16, 3 / 4)`. On any filtered probability space, the constant solution at
   `E₅` satisfies `timeAvg I → 1 / 16 = I₀` and
   `ω + κ (σ₂² - σ₃²) / 2 = 3 / 32 > 1 / 16 = max (I₀ - δ) δ`, yet `x(t) ≡ 3 / 4` is not
   almost surely logistically stable at `0`.
2. **`counterexample_thm24_parts1_2_full_vaccination`** (`main_2.tex:588-589`,
   Theorem `\ref{thm24}`, Parts 1 and 2): for `μ = 1`, `γ = 1`, `β = 4`, `κ = 1`, `δ = 1`, `ω = 0`,
   and `σ₁ = σ₂ = σ₃ = 0`, we have `R₀^s = 2 > 1`, `σ₁² / β = 0 < 1 = R₀ / 2`, and `s_d = 1 / 2`.
   The constant full-vaccination equilibrium `E₁ = (0, 0, 1)` is a valid coupled solution with
   `limsup S = 0 < 1 / 2 = s_d` (refuting `s_d ≤ limsup S` in Part 1) and
   `liminf I = 0 > -1 / 4 = (1 - s_d - 1) (μ / (μ + γ))` (refuting Part 2).
3. **`counterexample_thm24_part3_oscillating`** (`main_2.tex:590`, Theorem `\ref{thm24}`, Part 3):
   for the same parameters (`s_d = 1 / 2`), the continuous trajectories
   `S(t) = (1 + sin t) / 2`, `I(t) = 1 - S(t)`, `x(t) = 0` lie in `invariantSimplex` and
   satisfy `liminf S = 0 ≤ s_d ≤ 1 = limsup S`, yet `limsup_{t → ∞} I(t) = 1 > 1 / 2 = 1 - s_d`,
   refuting `limsup I ≤ 1 - s_d`.

## Main declarations

* `Papers.arxiv_2411_05369.errataParamsVax`, `Papers.arxiv_2411_05369.errataParamsThm24`:
  concrete parameter witnesses.
* `Papers.arxiv_2411_05369.counterexample_thm_vax_part1_positive_delta`: counterexample to
  Theorem `\ref{thm:vax}` Part 1 when `δ > 0`.
* `Papers.arxiv_2411_05369.counterexample_thm24_parts1_2_full_vaccination`: counterexample to
  Theorem `\ref{thm24}` Parts 1 and 2 at the absorbing boundary `E₁ = (0, 0, 1)`.
* `Papers.arxiv_2411_05369.counterexample_thm24_part3_oscillating`: counterexample to the upper
  bound `limsup I ≤ 1 - s_d` in Theorem `\ref{thm24}` Part 3.

## Source correspondence

* `main_2.tex` (`arXiv:2411.05369`):
  * Theorem `\ref{thm:vax}` Part 1 (`main_2.tex:373`):
    `counterexample_thm_vax_part1_positive_delta`.
  * Theorem `\ref{thm24}` Parts 1–3 (`main_2.tex:585-593`):
    `counterexample_thm24_parts1_2_full_vaccination`, `counterexample_thm24_part3_oscillating`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2411_05369

/-! ### 1. Concrete Parameter Witnesses -/

/-- Parameter witness for Theorem `\ref{thm:vax}` Part 1 with positive peer pressure `δ = 1 / 16`
and interior endemic equilibrium `E₅ = (1 / 8, 1 / 16, 3 / 4)`. -/
@[expose] def errataParamsVax : ModelParams where
  μ := 1
  β := 16
  γ := 1
  κ := 1
  ω := 3 / 32
  δ := 1 / 16
  σ₁ := 0
  σ₂ := 0
  σ₃ := 0
  hμ := by norm_num
  hβ := by norm_num
  hγ := by norm_num
  hκ := by norm_num
  hσ₁ := by norm_num
  hσ₂ := by norm_num
  hσ₃ := by norm_num

/-- Parameter witness for Theorem `\ref{thm24}` with `R₀ = R₀^s = 2 > 1`, `σ₁² / β = 0 < R₀ / 2`,
and stochastic susceptible threshold `s_d = 1 / 2`. -/
@[expose] def errataParamsThm24 : ModelParams where
  μ := 1
  β := 4
  γ := 1
  κ := 1
  ω := 0
  δ := 1
  σ₁ := 0
  σ₂ := 0
  σ₃ := 0
  hμ := by norm_num
  hβ := by norm_num
  hγ := by norm_num
  hκ := by norm_num
  hσ₁ := by norm_num
  hσ₂ := by norm_num
  hσ₃ := by norm_num

private lemma errataParamsThm24_props :
    errataParamsThm24.R₀ = 2 ∧ errataParamsThm24.R₀s = 2 ∧ errataParamsThm24.s_d = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [errataParamsThm24, ModelParams.R₀_def]; norm_num
  · simp only [errataParamsThm24, ModelParams.R₀s_def]; norm_num
  · simp only [errataParamsThm24, ModelParams.s_d_def, ModelParams.R₀_def]; norm_num

/-! ### 2. Private Helpers for Constant Solutions and Trigonometric Limits -/

section Helpers

private lemma isCoupledSIRSolution_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ W₁ P) (hW₂ : IsFilteredPreBrownianReal ℱ W₂ P)
    (hW₁_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₁ t ω))
    (hW₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₂ t ω))
    {p : ModelParams} {s₀ i₀ x₀ : ℝ}
    (hsim : (s₀, i₀, x₀) ∈ invariantSimplex)
    (hdS : p.sirDriftS s₀ i₀ x₀ = 0) (hdI : p.sirDriftI s₀ i₀ x₀ = 0)
    (hdX : p.sirDriftX s₀ i₀ x₀ = 0)
    (hsS : p.sirDiffS s₀ i₀ x₀ = 0) (hsI : p.sirDiffI s₀ i₀ x₀ = 0)
    (hsX : p.sirDiffX s₀ i₀ x₀ = 0) :
    IsCoupledSIRSolution ℱ P W₁ W₂ p
      (fun _ _ ↦ s₀) (fun _ _ ↦ i₀) (fun _ _ ↦ x₀) := by
  refine ⟨hW₁, hW₂, hW₁_cont, hW₂_cont, ?_, ?_, ?_, .of_forall fun _ _ ↦ hsim⟩
  · have hd0 : (fun _ _ ↦ p.sirDriftS s₀ i₀ x₀) = (0 : ℝ≥0 → Ω → ℝ) := by ext; simp [hdS]
    have hs0 : (fun _ _ ↦ p.sirDiffS s₀ i₀ x₀) = (0 : ℝ≥0 → Ω → ℝ) := by ext; simp [hsS]
    rw [hd0, hs0]
    exact IsItoProcess.const hW₁ hW₁_cont (stronglyMeasurable_const (b := s₀))
  · have hd0 : (fun _ _ ↦ p.sirDriftI s₀ i₀ x₀) = (0 : ℝ≥0 → Ω → ℝ) := by ext; simp [hdI]
    have hs0 : (fun _ _ ↦ p.sirDiffI s₀ i₀ x₀) = (0 : ℝ≥0 → Ω → ℝ) := by ext; simp [hsI]
    rw [hd0, hs0]
    exact IsItoProcess.const hW₁ hW₁_cont (stronglyMeasurable_const (b := i₀))
  · have hd0 : (fun _ _ ↦ p.sirDriftX s₀ i₀ x₀) = (0 : ℝ≥0 → Ω → ℝ) := by ext; simp [hdX]
    have hs0 : (fun _ _ ↦ p.sirDiffX s₀ i₀ x₀) = (0 : ℝ≥0 → Ω → ℝ) := by ext; simp [hsX]
    rw [hd0, hs0]
    exact IsItoProcess.const hW₂ hW₂_cont (stronglyMeasurable_const (b := x₀))

private lemma tendsto_timeAvg_const (c : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ timeAvg (fun _ ↦ c) (t : ℝ)) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ≥0)).mono fun t ht ↦ ?_)
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast ht)
  dsimp only
  rw [timeAvg_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [ht_pos.ne']

private lemma frequently_atTop_sin_eq_one : ∃ᶠ t : ℝ in atTop, Real.sin t = 1 := by
  rw [Filter.frequently_atTop]
  intro B
  obtain ⟨n, hn⟩ := exists_nat_ge ((max B 0 - Real.pi / 2) / (2 * Real.pi))
  refine ⟨Real.pi / 2 + (n : ℝ) * (2 * Real.pi), ?_, ?_⟩
  · have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 : max B 0 - Real.pi / 2 ≤ (n : ℝ) * (2 * Real.pi) := (div_le_iff₀ h2pi).mp hn
    linarith [le_max_left B 0]
  · rw [Real.sin_periodic.nat_mul n (Real.pi / 2), Real.sin_pi_div_two]

private lemma frequently_atTop_sin_eq_neg_one : ∃ᶠ t : ℝ in atTop, Real.sin t = -1 := by
  rw [Filter.frequently_atTop]
  intro B
  obtain ⟨n, hn⟩ := exists_nat_ge ((max B 0 + Real.pi / 2) / (2 * Real.pi))
  refine ⟨-(Real.pi / 2) + (n : ℝ) * (2 * Real.pi), ?_, ?_⟩
  · have h2pi : 0 < 2 * Real.pi := by positivity
    have h1 : max B 0 + Real.pi / 2 ≤ (n : ℝ) * (2 * Real.pi) := (div_le_iff₀ h2pi).mp hn
    linarith [le_max_left B 0]
  · rw [Real.sin_periodic.nat_mul n (-(Real.pi / 2)), Real.sin_neg, Real.sin_pi_div_two]

end Helpers

/-! ### 3. Main Counterexample Theorems -/

/-- **Counterexample to Theorem `\ref{thm:vax}`, Part 1 (`main_2.tex:373`) when `δ > 0`**:
take `p = errataParamsVax` (`μ = 1`, `γ = 1`, `β = 16`, `κ = 1`, `δ = 1 / 16`, `ω = 3 / 32`,
`σ₁ = σ₂ = σ₃ = 0`). On any filtered probability space with continuous filtered Brownian motions
`W₁, W₂`, the constant interior equilibrium `equilibriumE₅ p = (1 / 8, 1 / 16, 3 / 4)` is a
coupled SIR-replicator solution with `1 < p.R₀`, `1 < p.R₀s`, `timeAvg I → 1 / 16 = I₀`, and
`p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 > max (1 / 16 - p.δ) p.δ`, yet `x(t) ≡ 3 / 4` is not
almost surely logistically stable at `0`. -/
theorem counterexample_thm_vax_part1_positive_delta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ W₁ P) (hW₂ : IsFilteredPreBrownianReal ℱ W₂ P)
    (hW₁_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₁ t ω))
    (hW₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₂ t ω)) :
    let p : ModelParams := errataParamsVax
    let S : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1 / 8
    let I : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1 / 16
    let x : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 3 / 4
    let I₀ : ℝ := 1 / 16
    equilibriumE₅ p = (1 / 8, 1 / 16, 3 / 4) ∧
    1 < p.R₀ ∧
    1 < p.R₀s ∧
    IsCoupledSIRSolution ℱ P W₁ W₂ p S I x ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ timeAvg (fun s ↦ I s.toNNReal ω) (t : ℝ)) atTop (𝓝 I₀)) ∧
    p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 > max (I₀ - p.δ) p.δ ∧
    ¬ IsASLogisticallyStableAtZero P x := by
  intro p S I x I₀
  have hR₀ : p.R₀ = 8 := by simp [p, errataParamsVax, ModelParams.R₀_def]; norm_num
  have hR₀s : p.R₀s = 8 := by simp [p, errataParamsVax, ModelParams.R₀s_def]; norm_num
  have hx₅ : x₅ p = 3 / 4 := by
    simp only [p, errataParamsVax, x₅_def, ModelParams.R₀_def]
    norm_num
  have hE₅ : equilibriumE₅ p = (1 / 8, 1 / 16, 3 / 4) := by
    rw [equilibriumE₅_def, hx₅, hR₀]
    ext <;> simp [p, errataParamsVax]; norm_num
  have hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x := by
    refine isCoupledSIRSolution_const hW₁ hW₂ hW₁_cont hW₂_cont ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mem_invariantSimplex_iff]; norm_num
    · simp [p, errataParamsVax, ModelParams.sirDriftS_def]; norm_num
    · simp [p, errataParamsVax, ModelParams.sirDriftI_def]; norm_num
    · simp [p, errataParamsVax, ModelParams.sirDriftX_def]; norm_num
    · simp [p, errataParamsVax, ModelParams.sirDiffS_def]
    · simp [p, errataParamsVax, ModelParams.sirDiffI_def]
    · simp [p, errataParamsVax, ModelParams.sirDiffX_def]
  have hx_in : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω ∈ Set.Ioo (0 : ℝ) 1 :=
    .of_forall fun _ _ ↦ ⟨by norm_num [x], by norm_num [x]⟩
  have hcond : p.ω + p.κ * (p.σ₂ ^ 2 - p.σ₃ ^ 2) / 2 > max (I₀ - p.δ) p.δ := by
    simp only [p, errataParamsVax, I₀, gt_iff_lt, max_lt_iff]
    constructor <;> norm_num
  have hnot_stab : ¬ IsASLogisticallyStableAtZero P x := by
    rintro ⟨c, hc_pos, hae⟩
    obtain ⟨ω, hω⟩ := hae.exists
    have hzero : Tendsto (fun t : ℝ≥0 ↦ Real.log (x t ω / (1 - x t ω)) / (t : ℝ)) atTop (𝓝 0) := by
      dsimp only [x]
      exact tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    have hceq : -c = 0 := tendsto_nhds_unique hω hzero
    linarith
  exact ⟨hE₅, by linarith, by linarith, hsol, hx_in, .of_forall fun _ ↦ tendsto_timeAvg_const I₀,
    hcond, hnot_stab⟩

/-- **Counterexample to Theorem `\ref{thm24}`, Parts 1 and 2 (`main_2.tex:588-589`)**:
take `p = errataParamsThm24` (`μ = 1`, `γ = 1`, `β = 4`, `κ = 1`, `δ = 1`, `ω = 0`,
`σ₁ = σ₂ = σ₃ = 0`), so `1 < p.R₀s`, `p.σ₁ ^ 2 / p.β < p.R₀ / 2`, and `p.s_d = 1 / 2`.
On any filtered probability space with continuous filtered Brownian motions `W₁, W₂`, the
constant full-vaccination equilibrium `equilibriumE₁ = (0, 0, 1)` is a coupled SIR-replicator
solution with `limsup_{t → ∞} S(t) = 0 < 1 / 2 = p.s_d` (refuting `s_d ≤ limsup S` in Part 1)
and `liminf_{t → ∞} I(t) = 0 > -1 / 4 = (1 - p.s_d - 1) * (p.μ / (p.μ + p.γ))` (refuting Part 2). -/
theorem counterexample_thm24_parts1_2_full_vaccination {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ W₁ P) (hW₂ : IsFilteredPreBrownianReal ℱ W₂ P)
    (hW₁_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₁ t ω))
    (hW₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₂ t ω)) :
    let p : ModelParams := errataParamsThm24
    let S : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
    let I : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
    let x : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
    1 < p.R₀s ∧
    p.σ₁ ^ 2 / p.β < p.R₀ / 2 ∧
    p.s_d = 1 / 2 ∧
    IsCoupledSIRSolution ℱ P W₁ W₂ p S I x ∧
    (∀ ω : Ω, Filter.limsup (fun t : ℝ≥0 ↦ ((S t ω : ℝ) : EReal)) atTop < (p.s_d : EReal)) ∧
    (∀ ω : Ω,
      (((1 - p.s_d - 1) * (p.μ / (p.μ + p.γ)) : ℝ) : EReal) <
        Filter.liminf (fun t : ℝ≥0 ↦ ((I t ω : ℝ) : EReal)) atTop) := by
  intro p S I x
  obtain ⟨hR₀, hR₀s, hsd⟩ := errataParamsThm24_props
  have hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x := by
    refine isCoupledSIRSolution_const hW₁ hW₂ hW₁_cont hW₂_cont ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [mem_invariantSimplex_iff]; norm_num
    · simp [p, errataParamsThm24, ModelParams.sirDriftS_def]
    · simp [p, errataParamsThm24, ModelParams.sirDriftI_def]
    · simp [p, errataParamsThm24, ModelParams.sirDriftX_def]
    · simp [p, errataParamsThm24, ModelParams.sirDiffS_def]
    · simp [p, errataParamsThm24, ModelParams.sirDiffI_def]
    · simp [p, errataParamsThm24, ModelParams.sirDiffX_def]
  have hpart1 : ∀ ω : Ω,
      Filter.limsup (fun t : ℝ≥0 ↦ ((S t ω : ℝ) : EReal)) atTop < (p.s_d : EReal) := by
    intro ω
    have hlim : Filter.limsup (fun t : ℝ≥0 ↦ ((S t ω : ℝ) : EReal)) atTop = (0 : EReal) :=
      (tendsto_const_nhds (x := (0 : EReal))).limsup_eq
    rw [hlim, hsd]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hpart2 : ∀ ω : Ω,
      (((1 - p.s_d - 1) * (p.μ / (p.μ + p.γ)) : ℝ) : EReal) <
        Filter.liminf (fun t : ℝ≥0 ↦ ((I t ω : ℝ) : EReal)) atTop := by
    intro ω
    have hlim : Filter.liminf (fun t : ℝ≥0 ↦ ((I t ω : ℝ) : EReal)) atTop = (0 : EReal) :=
      (tendsto_const_nhds (x := (0 : EReal))).liminf_eq
    rw [hlim, hsd]
    refine EReal.coe_lt_coe_iff.mpr ?_
    simp only [p, errataParamsThm24]
    norm_num
  refine ⟨by linarith, ?_, hsd, hsol, hpart1, hpart2⟩
  rw [hR₀]
  simp only [p, errataParamsThm24]
  norm_num

private lemma isStronglyPredictable_fst_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    IsStronglyPredictable ℱ (fun (t : ℝ≥0) (_ : Ω) ↦ g t) := by
  have hfst : Measurable[ℱ.predictable, inferInstance] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map,
      BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioi (α := ℝ≥0)]
    refine MeasurableSpace.generateFrom_le fun s ⟨a, ha⟩ ↦ ?_
    subst ha
    rw [MeasurableSpace.map_def]
    have hpre : (Prod.fst : ℝ≥0 × Ω → ℝ≥0) ⁻¹' Ioi a = Ioi a ×ˢ univ := by ext ⟨t, ω⟩; simp
    rw [hpre]
    exact measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := a) MeasurableSet.univ
  exact (hg.measurable.comp hfst).stronglyMeasurable

private lemma integrableOn_Ioc_nnvolume_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ g (s : ℝ)) (Ioc 0 T) nnvolume := by
  have hsub : Ioc (0 : ℝ) (T : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := fun u hu ↦ ⟨⟨u, hu.1.le⟩, rfl⟩
  have hmap : (nnvolume.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
      inter_eq_right.mpr hsub]
  have hint_vol : IntegrableOn g (Ioc (0 : ℝ) (T : ℝ)) volume :=
    hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [IntegrableOn, ← hmap,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff] at hint_vol
  exact hint_vol

/-- **Strictly positive-`I` counterexample to Theorem `\ref{thm24}`, Parts 1 and 2**:
for `p = errataParamsThm24` (`1 < p.R₀s`, `p.σ₁ ^ 2 / p.β < p.R₀ / 2`, `p.s_d = 1 / 2`), the
boundary trajectory `S(t) = 0`, `I(t) = (1 / 2) exp(-2 t) > 0`, `x(t) = 1` is an exact
`IsCoupledSIRSolution` with `0 < I t ω` everywhere, `limsup_{t → ∞} S(t) = 0 < 1 / 2 = p.s_d`,
and `liminf_{t → ∞} I(t) = 0 > -1 / 4 = (1 - p.s_d - 1) * (p.μ / (p.μ + p.γ))`. -/
theorem counterexample_thm24_parts1_2_positive_I {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    (hW₁ : IsFilteredPreBrownianReal ℱ W₁ P) (hW₂ : IsFilteredPreBrownianReal ℱ W₂ P)
    (hW₁_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₁ t ω))
    (hW₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₂ t ω)) :
    let p : ModelParams := errataParamsThm24
    let S : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
    let I : ℝ≥0 → Ω → ℝ := fun t _ ↦ (1 / 2 : ℝ) * Real.exp (-2 * (t : ℝ))
    let x : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
    1 < p.R₀s ∧
    p.σ₁ ^ 2 / p.β < p.R₀ / 2 ∧
    p.s_d = 1 / 2 ∧
    (∀ (t : ℝ≥0) (ω : Ω), 0 < I t ω) ∧
    IsCoupledSIRSolution ℱ P W₁ W₂ p S I x ∧
    (∀ ω : Ω, Filter.limsup (fun t : ℝ≥0 ↦ ((S t ω : ℝ) : EReal)) atTop < (p.s_d : EReal)) ∧
    (∀ ω : Ω,
      (((1 - p.s_d - 1) * (p.μ / (p.μ + p.γ)) : ℝ) : EReal) <
        Filter.liminf (fun t : ℝ≥0 ↦ ((I t ω : ℝ) : EReal)) atTop) := by
  intro p S I x
  obtain ⟨hR₀, hR₀s, hsd⟩ := errataParamsThm24_props
  have hI_pos : ∀ (t : ℝ≥0) (ω : Ω), 0 < I t ω := fun t _ ↦ by
    dsimp only [I]; positivity
  have hI_cont_det : Continuous (fun t : ℝ≥0 ↦ (1 / 2 : ℝ) * Real.exp (-2 * (t : ℝ))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val))
  have hI_ito : IsItoProcess ℱ W₁ P I
      (fun t ω ↦ p.sirDriftI (S t ω) (I t ω) (x t ω))
      (fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) := by
    have hdI : (fun t ω ↦ p.sirDriftI (S t ω) (I t ω) (x t ω)) =
        fun (t : ℝ≥0) (_ : Ω) ↦ -Real.exp (-2 * (t : ℝ)) := by
      ext t ω; simp [p, errataParamsThm24, S, I, ModelParams.sirDriftI_def]; ring
    have hsI : (fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) = 0 := by
      ext t ω; simp [p, errataParamsThm24, S, ModelParams.sirDiffI_def]
    rw [hdI, hsI]
    have hI_pred : IsStronglyPredictable ℱ I :=
      isStronglyPredictable_fst_comp ℱ hI_cont_det
    have hb_pred : IsStronglyPredictable ℱ
        (fun (t : ℝ≥0) (_ : Ω) ↦ -Real.exp (-2 * (t : ℝ))) :=
      isStronglyPredictable_fst_comp ℱ
        (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).neg
    have hb_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        IntegrableOn (fun s : ℝ≥0 ↦ -Real.exp (-2 * (s : ℝ))) (Ioc 0 T) nnvolume :=
      .of_forall fun _ ↦
        integrableOn_Ioc_nnvolume_of_continuous
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg
    refine ⟨hW₁, hW₁_cont, hI_pred, .of_forall fun _ ↦ hI_cont_det, hb_pred, hb_int,
      ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ MemLp.zero⟩, ?_⟩
    filter_upwards [hW₁.localItoIntegral_zero_indist hW₁_cont] with ω hz t
    simp only [hz t, Pi.zero_apply, add_zero]
    have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ range ((↑) : ℝ≥0 → ℝ) := fun u hu ↦ ⟨⟨u, hu.1.le⟩, rfl⟩
    have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
        volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
      rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
        Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
        inter_eq_right.mpr hsub]
    have h1 := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
      (μ := nnvolume.restrict (Ioc 0 t)) (g := fun s : ℝ ↦ -Real.exp (-2 * s))
    have hint_eq : ∫ s in Ioc 0 t, -Real.exp (-2 * (s : ℝ)) ∂nnvolume =
        ∫ s in (0 : ℝ)..(t : ℝ), -Real.exp (-2 * s) := by
      rw [hmap, ← intervalIntegral.integral_of_le t.coe_nonneg] at h1
      exact (MeasureTheory.integral_congr_ae (.of_forall fun s ↦ by simp)).trans h1.symm
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ),
        HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * u)) (-Real.exp (-2 * s)) s :=
      fun s _ ↦ by
        have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * u))
            ((1 / 2 : ℝ) * (-2 * Real.exp (-2 * s))) s := by
          simpa [mul_comm] using
            (((hasDerivAt_id s).const_mul (-2 : ℝ)).exp).const_mul (1 / 2 : ℝ)
        convert hd using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.intervalIntegrable 0 t)
    rw [hint_eq, hftc]
    dsimp only [I]
    simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one]
    ring
  have hsol : IsCoupledSIRSolution ℱ P W₁ W₂ p S I x := by
    refine ⟨hW₁, hW₂, hW₁_cont, hW₂_cont, ?_, hI_ito, ?_, ?_⟩
    · have hdS : (fun t ω ↦ p.sirDriftS (S t ω) (I t ω) (x t ω)) = 0 := by
        ext t ω; simp [p, errataParamsThm24, S, x, ModelParams.sirDriftS_def]
      have hsS : (fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) = 0 := by
        ext t ω; simp [p, errataParamsThm24, S, ModelParams.sirDiffS_def]
      rw [hdS, hsS]
      exact IsItoProcess.const hW₁ hW₁_cont (stronglyMeasurable_const (b := (0 : ℝ)))
    · have hdX : (fun t ω ↦ p.sirDriftX (S t ω) (I t ω) (x t ω)) = 0 := by
        ext t ω; simp [p, errataParamsThm24, x, ModelParams.sirDriftX_def]
      have hsX : (fun t ω ↦ p.sirDiffX (S t ω) (I t ω) (x t ω)) = 0 := by
        ext t ω; simp [p, errataParamsThm24, x, ModelParams.sirDiffX_def]
      rw [hdX, hsX]
      exact IsItoProcess.const hW₂ hW₂_cont (stronglyMeasurable_const (b := (1 : ℝ)))
    · refine .of_forall fun ω t ↦ ?_
      rw [mem_invariantSimplex_iff]
      dsimp only [S, I, x]
      have hexp_pos : 0 < Real.exp (-2 * (t : ℝ)) := Real.exp_pos _
      have hexp_le : Real.exp (-2 * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) t.coe_nonneg)
      exact ⟨le_rfl, mul_nonneg (by norm_num) hexp_pos.le, by linarith, zero_le_one, le_rfl⟩
  have hpart1 : ∀ ω : Ω,
      Filter.limsup (fun t : ℝ≥0 ↦ ((S t ω : ℝ) : EReal)) atTop < (p.s_d : EReal) := by
    intro ω
    have hlim : Filter.limsup (fun t : ℝ≥0 ↦ ((S t ω : ℝ) : EReal)) atTop = (0 : EReal) :=
      (tendsto_const_nhds (x := (0 : EReal))).limsup_eq
    rw [hlim, hsd]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hpart2 : ∀ ω : Ω,
      (((1 - p.s_d - 1) * (p.μ / (p.μ + p.γ)) : ℝ) : EReal) <
        Filter.liminf (fun t : ℝ≥0 ↦ ((I t ω : ℝ) : EReal)) atTop := by
    intro ω
    have hI_tendsto : Tendsto (fun t : ℝ≥0 ↦ I t ω) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t : ℝ≥0 ↦ (-2 : ℝ) * (t : ℝ)) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by norm_num)
          (NNReal.tendsto_coe_atTop.mpr tendsto_id)
      simpa [I] using (Real.tendsto_exp_atBot.comp hneg).const_mul (1 / 2 : ℝ)
    have hlim : Filter.liminf (fun t : ℝ≥0 ↦ ((I t ω : ℝ) : EReal)) atTop = (0 : EReal) :=
      (EReal.tendsto_coe.mpr hI_tendsto).liminf_eq
    rw [hlim, hsd]
    refine EReal.coe_lt_coe_iff.mpr ?_
    simp only [p, errataParamsThm24]
    norm_num
  refine ⟨by linarith, ?_, hsd, hI_pos, hsol, hpart1, hpart2⟩
  rw [hR₀]
  simp only [p, errataParamsThm24]
  norm_num

/-- **Counterexample to Theorem `\ref{thm24}`, Part 3 (`main_2.tex:590`)**:
for `p = errataParamsThm24` (`1 < p.R₀s`, `p.σ₁ ^ 2 / p.β < p.R₀ / 2`, `p.s_d = 1 / 2`), the
continuous trajectories `S(t) = (1 + sin t) / 2`, `I(t) = 1 - S(t)`, `x(t) = 0` lie in
`invariantSimplex` and satisfy `liminf_{t → ∞} S(t) = 0 ≤ p.s_d ≤ 1 = limsup_{t → ∞} S(t)`, yet
`limsup_{t → ∞} I(t) = 1 > 1 / 2 = 1 - p.s_d`, refuting `limsup I ≤ 1 - s_d`. -/
theorem counterexample_thm24_part3_oscillating :
    let p : ModelParams := errataParamsThm24
    let S : ℝ → ℝ := fun t ↦ (1 + Real.sin t) / 2
    let I : ℝ → ℝ := fun t ↦ 1 - S t
    let x : ℝ → ℝ := fun _ ↦ 0
    1 < p.R₀s ∧
    p.σ₁ ^ 2 / p.β < p.R₀ / 2 ∧
    0 < p.s_d ∧
    p.s_d < 1 ∧
    Continuous S ∧
    Continuous I ∧
    Continuous x ∧
    (∀ t : ℝ, (S t, I t, x t) ∈ invariantSimplex) ∧
    Filter.liminf (fun t : ℝ ↦ ((S t : ℝ) : EReal)) atTop = (0 : EReal) ∧
    Filter.limsup (fun t : ℝ ↦ ((S t : ℝ) : EReal)) atTop = (1 : EReal) ∧
    Filter.liminf (fun t : ℝ ↦ ((S t : ℝ) : EReal)) atTop ≤ (p.s_d : EReal) ∧
    (p.s_d : EReal) ≤ Filter.limsup (fun t : ℝ ↦ ((S t : ℝ) : EReal)) atTop ∧
    Filter.limsup (fun t : ℝ ↦ ((I t : ℝ) : EReal)) atTop = (1 : EReal) ∧
    ((1 - p.s_d : ℝ) : EReal) < Filter.limsup (fun t : ℝ ↦ ((I t : ℝ) : EReal)) atTop := by
  intro p S I x
  obtain ⟨hR₀, hR₀s, hsd⟩ := errataParamsThm24_props
  have hS_cont : Continuous S := (continuous_const.add Real.continuous_sin).div_const 2
  have hI_cont : Continuous I := continuous_const.sub hS_cont
  have hx_cont : Continuous x := continuous_const
  have hsim : ∀ t : ℝ, (S t, I t, x t) ∈ invariantSimplex := fun t ↦ by
    rw [mem_invariantSimplex_iff]
    dsimp only [S, I, x]
    have hlo := Real.neg_one_le_sin t
    have hhi := Real.sin_le_one t
    refine ⟨by linarith, by linarith, by linarith, le_rfl, zero_le_one⟩
  have hS_liminf : Filter.liminf (fun t : ℝ ↦ ((S t : ℝ) : EReal)) atTop = (0 : EReal) := by
    refine le_antisymm ?_ ?_
    · refine Filter.liminf_le_of_frequently_le
        (frequently_atTop_sin_eq_neg_one.mono fun t ht ↦ ?_) (by isBoundedDefault)
      dsimp only [S]; rw [ht]; norm_num
    · refine Filter.le_liminf_of_le (by isBoundedDefault) (.of_forall fun t ↦ ?_)
      exact EReal.coe_le_coe_iff.mpr (mem_invariantSimplex_iff.mp (hsim t)).1
  have hS_limsup : Filter.limsup (fun t : ℝ ↦ ((S t : ℝ) : EReal)) atTop = (1 : EReal) := by
    refine le_antisymm ?_ ?_
    · refine Filter.limsup_le_of_le (by isBoundedDefault) (.of_forall fun t ↦ ?_)
      have hst := mem_invariantSimplex_iff.mp (hsim t)
      exact EReal.coe_le_coe_iff.mpr (by linarith [hst.2.1, hst.2.2.1])
    · refine Filter.le_limsup_of_frequently_le
        (frequently_atTop_sin_eq_one.mono fun t ht ↦ ?_) (by isBoundedDefault)
      dsimp only [S]; rw [ht]; norm_num
  have hI_limsup : Filter.limsup (fun t : ℝ ↦ ((I t : ℝ) : EReal)) atTop = (1 : EReal) := by
    refine le_antisymm ?_ ?_
    · refine Filter.limsup_le_of_le (by isBoundedDefault) (.of_forall fun t ↦ ?_)
      have hst := mem_invariantSimplex_iff.mp (hsim t)
      exact EReal.coe_le_coe_iff.mpr (by linarith [hst.1, hst.2.2.1])
    · refine Filter.le_limsup_of_frequently_le
        (frequently_atTop_sin_eq_neg_one.mono fun t ht ↦ ?_) (by isBoundedDefault)
      dsimp only [I, S]; rw [ht]; norm_num
  refine ⟨by linarith, ?_, ?_, ?_, hS_cont, hI_cont, hx_cont, hsim,
    hS_liminf, hS_limsup, ?_, ?_, hI_limsup, ?_⟩
  · rw [hR₀]; simp only [p, errataParamsThm24]; norm_num
  · rw [hsd]; norm_num
  · rw [hsd]; norm_num
  · rw [hS_liminf, hsd]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
  · rw [hS_limsup, hsd]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
  · rw [hI_limsup, hsd]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)

end Papers.arxiv_2411_05369

end
end
